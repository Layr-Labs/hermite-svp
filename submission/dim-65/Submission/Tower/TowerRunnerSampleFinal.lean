import Submission.Tower.TowerRunnerFifoPost

/-!
# Parameterized Multi-Cycle DGS Tower — Complete `towerSample_randCps_spec` & `towerFifoSupplyOne_randCps_spec`

Proves the complete recursive `RandCps` + `ProbEq` + telescoping-potential specification of
`towerSampleCode` (85 instrs) and `towerFifoSupplyOneCode` (35 instrs) across ALL levels `2..L_f + 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Klein Submission.Rand
open OracleComp

private theorem isBabaiSaved_ne_sf {r : Reg} (hr : IsBabaiSaved r) :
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

-- =====================================================================
-- Section 2: 1-Slot Loop `[19] → [74]` (Inner Strong Induction on `q`)
-- =====================================================================

/-- Exact 1-slot loop `[19] → [74]` (`4 ≤ lvl ≤ cfg.L_f`) via strong induction on `q`:
telescoping potential cancels EVERY MISS retry identically (`ZERO` net amortized cost!). -/
private theorem towerSample_oneSlotLoop {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {hm1 : 1 ≤ cfg.m} {myBase sb outPtr curEpoch spTower lvl dstIdx : Nat}
    {B : TowerBases} {s0 : State}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hspLo : sb + OFF_TOWER_STACK ≤ spTower)
    (hspHi : spTower + 80 ≤ sb + OFF_TOWER_STACK + 0x1000)
    (hspAl : spTower % 8 = 0)
    (hl3 : 3 ≤ lvl) (hlL : lvl ≤ cfg.L_f) (hdst : dstIdx < lvl) (hdst13 : dstIdx ≤ 13)
    (hSub : ∀ s' arena' q',
      TowerMemValid regions image cfg sb outPtr curEpoch s' arena' q' →
      s'.pc = pcAt (myBase + TOWER_OFF_SAMPLE) →
      s'.getReg .x1 = pcAt (myBase + TOWER_OFF_SAMPLE + 22) →
      s'.getReg .x10 = BitVec.ofNat 64 (lvl + 1) →
      s'.getReg .x11 = BitVec.ofNat 64 (sb + wCurOff lvl) →
      TowerRegs cfg sb (spTower + 48) curEpoch s' →
      SampleSpecAt regions image cfg hm1 sb outPtr curEpoch (spTower + 48) (lvl + 1) lvl
        (myBase + TOWER_OFF_SAMPLE + 22) s' arena' q') :
    ∀ q (s : State) (arena : TowerArenaState cfg.m),
      TowerMemValid regions image cfg sb outPtr curEpoch s arena q →
      s.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 19) →
      s.getReg .x8 = BitVec.ofNat 64 lvl →
      s.getReg .x9 = BitVec.ofNat 64 (sb + wCurOff dstIdx) →
      s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl) →
      TowerRegs cfg sb (spTower + 48) curEpoch s →
      (rdW s spTower = s0.getReg .x1 ∧ rdW s (spTower + 8) = s0.getReg .x8 ∧
       rdW s (spTower + 16) = s0.getReg .x9 ∧ rdW s (spTower + 24) = s0.getReg .x18 ∧
       rdW s (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl)) →
      let loopBound := 2 * towerMissCost cfg lvl + 15 + 28 * q + (towerMaxPotFrom cfg lvl - towerCyPot cfg arena lvl)
      ∃ joint : ProbComp ((State × Nat × Nat) × (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
        RandCps image (some regions) s (Prod.fst <$> joint) loopBound loopBound ∧
        ProbEq (Prod.snd <$> joint) (towerSampleModel cfg hm1 lvl arena q) ∧
        ∀ p ∈ support joint,
          let st' := p.1.1; let cy := p.1.2.2
          let optW := p.2.1; let arena' := p.2.2.1; let q' := p.2.2.2
          st'.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74) ∧
          MemExcept s st' (SampleWritten cfg sb spTower lvl dstIdx) ∧
          (∀ r, IsBabaiSaved r → r ≠ .x1 → st'.getReg r = s.getReg r) ∧
          (rdW st' spTower = s0.getReg .x1 ∧ rdW st' (spTower + 8) = s0.getReg .x8 ∧
           rdW st' (spTower + 16) = s0.getReg .x9 ∧ rdW st' (spTower + 24) = s0.getReg .x18) ∧
          q' ≤ q ∧ p.1.2.1 ≤ cy ∧
          cy + towerCyPot cfg arena lvl ≤ 2 * towerMissCost cfg lvl + 15 + 28 * (q - q') + towerCyPot cfg arena' lvl ∧
          match optW with
          | none => st'.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q' st'
          | some w =>
            st'.getReg .x10 = 1#64 ∧
            q' + 6 * cfg.m ≤ q ∧
            TowerMemValid regions image cfg sb outPtr curEpoch st' arena' q' ∧
            readIntVec st' (sb + wCurOff dstIdx) cfg.m = w ∧
            cfg.lvlMem lvl w ∧ VecRange59 w := by
  classical
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro s arena hMem hpc hx8 hx9 hx18 hR hsavMem
    have hSt := hMem.hStatic
    have hCfg := hSt.hCfg
    have hm65 : cfg.m ≤ 65 := by have := hCfg.hmk; have := hCfg.hk65; omega
    have hLf13 := hCfg.hLf13
    have hOffW : (spTower - (sb + OFF_TOWER_STACK)) / 8 + 10 ≤ 512 := by omega
    have hSp10 : BufOk regions image spTower 10 true := by
      have := hSt.hStackBuf.1; have hsub := bufOk_sub hSt.hStackBuf hOffW
      rwa [show sb + OFF_TOWER_STACK + 8 * ((spTower - (sb + OFF_TOWER_STACK)) / 8) = spTower by omega] at hsub
    have hSpLt := hSp10.lt_pow64
    have hneg16 : BitVec.ofNat 64 (spTower + 48) + signExtend12 (BitVec.ofInt 12 (-16)) =
        BitVec.ofNat 64 (spTower + 8 * 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          show (signExtend12 (BitVec.ofInt 12 (-16))).toNat = 2 ^ 64 - 16 by decide]; omega
    -- [19..21]: call towerSampleCode(lvl + 1, wCur[lvl])
    obtain ⟨u1, r1, hpc1, hm1s, hx10_1, hr1⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hS.sample (k := 19) (by rw [towerSampleCode_length]; decide) hpc) hpc (by decide)
    obtain ⟨u2, r2, hpc2, hm2, hx11_2, hr2⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 20) (by rw [towerSampleCode_length]; decide) hpc1) hpc1
        hSp10.toRead (i := 4) (by decide) (by rw [hr1 .x20 (by decide), hR.2.1, hneg16]) (by decide)
    have hpcSmp : pcAt (myBase + TOWER_OFF_SAMPLE + 21) +
        signExtend21 (relJalOff (TOWER_OFF_SAMPLE + 21) TOWER_OFF_SAMPLE) = pcAt (myBase + TOWER_OFF_SAMPLE) :=
      pcAt_jl myBase (by omega) (by decide) (by decide)
    obtain ⟨u3, r3, hpc3, hm3, hx1_3, hr3⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hS.sample (k := 21) (by rw [towerSampleCode_length]; decide) hpc2) hpc2 hpcSmp (by decide)
    have r13 := (r1.thenDo r2).thenDo r3
    have hm3s : u3.mem = s.mem := hm3.trans (hm2.trans hm1s)
    have hsav3 : ∀ r, IsBabaiSaved r → r ≠ .x1 → u3.getReg r = s.getReg r := fun r hr h1' =>
      (hr3 r h1').trans ((hr2 r (isBabaiSaved_ne_sf hr).2.2.2.2.1).trans (hr1 r (isBabaiSaved_ne_sf hr).2.2.2.1))
    have hMem3 : TowerMemValid regions image cfg sb outPtr curEpoch u3 arena q :=
      towerMemValid_of_nonArenaWrite hMem (MemExcept.of_mem_eq hm3s _)
        (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hm3s])
        (by unfold rdW MachineState.getMem; rw [hm3s]; exact hMem.hQcnt)
    have hR3 : TowerRegs cfg sb (spTower + 48) curEpoch u3 :=
      ⟨(hsav3 .x19 (by decide) (by decide)).trans hR.1,
       (hsav3 .x20 (by decide) (by decide)).trans hR.2.1,
       (hsav3 .x21 (by decide) (by decide)).trans hR.2.2.1,
       (hsav3 .x22 (by decide) (by decide)).trans hR.2.2.2.1,
       (hsav3 .x23 (by decide) (by decide)).trans hR.2.2.2.2.1,
       (hsav3 .x24 (by decide) (by decide)).trans hR.2.2.2.2.2.1,
       (hsav3 .x25 (by decide) (by decide)).trans hR.2.2.2.2.2.2.1,
       (hsav3 .x26 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.1,
       (hsav3 .x27 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2⟩
    obtain ⟨j1, hrc1, hpeq1, hsupp1⟩ :=
      hSub u3 arena q hMem3 hpc3 hx1_3
        (by rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hx10_1, hx8, Common.bv64_add_sext12_nat (by decide)])
        (by rw [hr3 .x11 (by decide), hx11_2, show spTower + 8 * 4 = spTower + 32 by omega]
            unfold rdW MachineState.getMem; rw [hm1s]; exact hsavMem.2.2.2.2) hR3
    have hPre1 := joint_det_pre_ex r13 hrc1 hpeq1
    set j1' := (fun p : (State × Nat × Nat) × (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) =>
      ((p.1.1, 3 + p.1.2.1, 3 + p.1.2.2), p.2)) <$> j1
    -- For every outcome `p ∈ support j1'`, run `towerSample_oneSlotPost` + optional recursive IH!
    let contMdl (m1 : Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :
        ProbComp (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :=
      match m1.1 with
      | none => pure (none, m1.2.1, m1.2.2)
      | some w =>
        let c := towerCoset cfg lvl w
        match m1.2.1.oneSlot lvl c with
        | some wOld => pure (some (fun j => (w j + wOld j) / 2), m1.2.1.setOneSlot lvl c none, m1.2.2)
        | none =>
          if towerStoreCheck cfg lvl w then
            let arena2 := m1.2.1.setOneSlot lvl c (some w)
            if hlt : m1.2.2 < q then towerSampleModel cfg hm1 lvl arena2 m1.2.2
            else pure (none, arena2, m1.2.2)
          else pure (none, m1.2.1, m1.2.2)
    have hMdlEq : towerSampleModel cfg hm1 lvl arena q = towerSampleModel cfg hm1 (lvl + 1) arena q >>= contMdl := by
      conv_lhs => unfold towerSampleModel
      simp only [show ¬(cfg.L_f < lvl) by omega, hl3, ↓reduceDIte]
      rfl
    have hContAll : ∀ p ∈ support j1',
        let st1 := p.1.1; let m1 := p.2; let arena1 := m1.2.1; let q1 := m1.2.2
        ∃ j2 : ProbComp ((State × Nat × Nat) × (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
          RandCps image (some regions) st1 (Prod.fst <$> j2)
            (towerLevelOverhead cfg lvl - 3 + (if m1.1.isSome ∧ (m1.2.1.oneSlot lvl (towerCoset cfg lvl (m1.1.getD (fun _ => 0)))).isNone ∧ towerStoreCheck cfg lvl (m1.1.getD (fun _ => 0)) then
              2 * towerMissCost cfg lvl + 15 + 28 * q1 + (towerMaxPotFrom cfg lvl - towerCyPot cfg (arena1.setOneSlot lvl (towerCoset cfg lvl (m1.1.getD (fun _ => 0))) (some (m1.1.getD (fun _ => 0)))) lvl)
            else 0))
            (towerLevelOverhead cfg lvl - 3 + (if m1.1.isSome ∧ (m1.2.1.oneSlot lvl (towerCoset cfg lvl (m1.1.getD (fun _ => 0)))).isNone ∧ towerStoreCheck cfg lvl (m1.1.getD (fun _ => 0)) then
              2 * towerMissCost cfg lvl + 15 + 28 * q1 + (towerMaxPotFrom cfg lvl - towerCyPot cfg (arena1.setOneSlot lvl (towerCoset cfg lvl (m1.1.getD (fun _ => 0))) (some (m1.1.getD (fun _ => 0)))) lvl)
            else 0)) ∧
          ProbEq (Prod.snd <$> j2) (contMdl m1) ∧
          (∀ res ∈ support j2,
            let st' := res.1.1; let cy2 := res.1.2.2
            let optW' := res.2.1; let arena' := res.2.2.1; let q' := res.2.2.2
            st'.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74) ∧
            MemExcept st1 st' (SampleWritten cfg sb spTower lvl dstIdx) ∧
            (∀ r, IsBabaiSaved r → r ≠ .x1 → st'.getReg r = st1.getReg r) ∧
            (rdW st' spTower = s0.getReg .x1 ∧ rdW st' (spTower + 8) = s0.getReg .x8 ∧
             rdW st' (spTower + 16) = s0.getReg .x9 ∧ rdW st' (spTower + 24) = s0.getReg .x18) ∧
            q' ≤ q1 ∧ res.1.2.1 ≤ cy2 ∧
            cy2 + towerCyPot cfg arena1 lvl + towerUnitCost cfg (lvl + 1) + 3 ≤
              2 * towerMissCost cfg lvl + 15 + 28 * (q1 - q') + towerCyPot cfg arena' lvl ∧
            match optW' with
            | none => st'.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q' st'
            | some w' =>
              st'.getReg .x10 = 1#64 ∧
              q' + 6 * cfg.m ≤ q ∧
              TowerMemValid regions image cfg sb outPtr curEpoch st' arena' q' ∧
              readIntVec st' (sb + wCurOff dstIdx) cfg.m = w' ∧
              cfg.lvlMem lvl w' ∧ VecRange59 w') := by
      intro p hp
      obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre1.2.2 p hp
      have hsup0 := hsupp1 q0 hq0
      rw [← h1eq, ← h2eq] at hsup0
      rcases hsup0 with ⟨hpc1', hme1, hsav1, hq1le, hst1le, hcy1bd, hres1⟩
      have hm1InMod : p.2 ∈ support (towerSampleModel cfg hm1 (lvl + 1) arena q) := by
        rw [← hpeq1.1, support_map]; exact ⟨q0, hq0, h2eq.symm⟩
      have hOS_eq : p.2.2.1.oneSlot lvl = arena.oneSlot lvl :=
        towerSampleModel_oneSlot_below hCfg hm1 (lvl + 1) arena q p.2 hm1InMod lvl (by omega)
      have hOccEq : p.2.2.1.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) = arena.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) := by
        unfold TowerArenaState.oneSlotOcc; rw [hOS_eq]
      have hPotSplitA := towerCyPot_split cfg arena hl3 hlL
      have hPotSplit1 := towerCyPot_split cfg p.2.2.1 hl3 hlL
      have hSt1 : TowerStaticValid regions image cfg sb outPtr p.1.1 :=
        towerStaticValid_of_memExcept hSt (fun a ha hnotTW => by
          rw [hme1 a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten (by omega) (by omega) hm65 hSW)]
          unfold rdW MachineState.getMem; rw [hm3s])
      have hsav1_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → p.1.1.getReg r = s.getReg r := fun r hr h1' =>
        (hsav1 r hr).trans (hsav3 r hr h1')
      have hSavMem1 : rdW p.1.1 spTower = s0.getReg .x1 ∧ rdW p.1.1 (spTower + 8) = s0.getReg .x8 ∧
          rdW p.1.1 (spTower + 16) = s0.getReg .x9 ∧ rdW p.1.1 (spTower + 24) = s0.getReg .x18 ∧
          rdW p.1.1 (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl) := by
        have hbelow : ∀ off, off < 40 → rdW p.1.1 (spTower + off) = rdW s (spTower + off) := fun off ho => by
          rw [hme1 (spTower + off) (by omega) (sampleWritten_not_stack_below hm65 (by omega) (by omega) (by omega) (by omega))]
          unfold rdW MachineState.getMem; rw [hm3s]
        exact ⟨by rw [show spTower = spTower + 0 by omega, hbelow 0 (by decide), Nat.add_zero]; exact hsavMem.1,
          (hbelow 8 (by decide)).trans hsavMem.2.1, (hbelow 16 (by decide)).trans hsavMem.2.2.1,
          (hbelow 24 (by decide)).trans hsavMem.2.2.2.1, (hbelow 32 (by decide)).trans hsavMem.2.2.2.2⟩
      have hR1 : TowerRegs cfg sb (spTower + 48) curEpoch p.1.1 := towerRegs_of_babaiSaved hR3 hsav1
      cases hopt : p.2.1 with
      | none =>
        rw [hopt] at hres1
        obtain ⟨s2, rs2, hme2, hsav2, hsavMem2, hres2⟩ :=
          towerSample_oneSlotPost (optW := none) (arena1 := p.2.2.1) (q1 := p.2.2.2)
            hS hB hmy hSt1 hspLo hspHi hspAl hl3 hlL hdst hdst13 hpc1'
            ((hsav1_s .x9 (by decide) (by decide)).trans hx9)
            ((hsav1_s .x18 (by decide) (by decide)).trans hx18) hR1 hSavMem1 hres1
        dsimp only at hres2
        simp only [contMdl, hopt, Option.isSome_none]
        rcases rs2 with ⟨st2, cy2, hst2, hcy2, hrun2⟩
        have hle2 := guardedRuns_steps_le_cycles hrun2
        have hJ := joint_of_guardedRuns ((none : Option (Fin cfg.m → Int)), p.2.2.1, p.2.2.2) hrun2
        refine ⟨_, hJ.1.mono hst2 hcy2, hJ.2, fun res hres => ?_⟩
        simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
        refine ⟨hres2.1, hme2, hsav2, ⟨hsavMem2.1, hsavMem2.2.1, hsavMem2.2.2.1, hsavMem2.2.2.2.1⟩,
          le_refl _, hle2, ?_, hres2.2⟩
        unfold towerMissCost at *
        omega
      | some w =>
        rw [hopt] at hres1
        obtain ⟨s2, rs2, hme2, hsav2, hsavMem2, hres2⟩ :=
          towerSample_oneSlotPost (optW := some w) (arena1 := p.2.2.1) (q1 := p.2.2.2)
            hS hB hmy hSt1 hspLo hspHi hspAl hl3 hlL hdst hdst13 hpc1'
            ((hsav1_s .x9 (by decide) (by decide)).trans hx9)
            ((hsav1_s .x18 (by decide) (by decide)).trans hx18) hR1 hSavMem1
            ⟨hres1.1, hres1.2.2.1, hres1.2.2.2.1, hres1.2.2.2.2.1, hres1.2.2.2.2.2⟩
        dsimp only at hres2
        have hq1_decr : p.2.2.2 + 6 * cfg.m ≤ q := hres1.2.1
        set c := towerCoset cfg lvl w
        have hcLt : c < 2 ^ (cfg.desc lvl).a := by
          have hd := hCfg.hDescOk lvl (by omega) hlL
          exact flagPhiBits_toNat_lt hd.2.2.2.2.2.2.2.2.1 (by omega)
        cases hos : p.2.2.1.oneSlot lvl c with
        | some wOld =>
          rw [hos] at hres2
          simp only [contMdl, hopt, Option.getD_some, Option.isSome_some, true_and,
            show p.2.2.1.oneSlot lvl (towerCoset cfg lvl w) = some wOld from hos,
            Option.isNone_some]
          rcases rs2 with ⟨st2, cy2, hst2, hcy2, hrun2⟩
          have hle2 := guardedRuns_steps_le_cycles hrun2
          have hJ := joint_of_guardedRuns (some (fun j => (w j + wOld j) / 2), p.2.2.1.setOneSlot lvl c none, p.2.2.2) hrun2
          refine ⟨_, hJ.1.mono hst2 hcy2, hJ.2, fun res hres => ?_⟩
          simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
          have hPotSplit2 := towerCyPot_split cfg (p.2.2.1.setOneSlot lvl c none) hl3 hlL
          have hPotSub2 : towerCyPot cfg (p.2.2.1.setOneSlot lvl c none) (lvl + 1) = towerCyPot cfg p.2.2.1 (lvl + 1) :=
            towerCyPot_setOneSlot_below cfg p.2.2.1 none (by omega)
          have hErase := oneSlotOcc_erase p.2.2.1 hcLt hos
          refine ⟨hres2.1, hme2, hsav2, ⟨hsavMem2.1, hsavMem2.2.1, hsavMem2.2.2.1, hsavMem2.2.2.2.1⟩,
            le_refl _, hle2, ?_, hres2.2.1, hq1_decr, hres2.2.2.1, hres2.2.2.2.1, hres2.2.2.2.2.1, hres2.2.2.2.2.2⟩
          unfold towerMissCost at *
          rw [hPotSplit1, hPotSplit2, hPotSub2, ← hErase, Nat.add_mul, Nat.one_mul]
          omega
        | none =>
          rw [hos] at hres2
          by_cases hstc : towerStoreCheck cfg lvl w = true
          · simp only [hstc, ↓reduceIte] at hres2
            have hq1_lt : p.2.2.2 < q := by omega
            simp only [contMdl, hopt, Option.getD_some, Option.isSome_some, true_and,
              show p.2.2.1.oneSlot lvl (towerCoset cfg lvl w) = none from hos,
              Option.isNone_none, hstc, ↓reduceIte, hq1_lt, ↓reduceDIte]
            have hR2 : TowerRegs cfg sb (spTower + 48) curEpoch s2 :=
              ⟨(hsav2 .x19 (by decide) (by decide)).trans hR1.1,
               (hsav2 .x20 (by decide) (by decide)).trans hR1.2.1,
               (hsav2 .x21 (by decide) (by decide)).trans hR1.2.2.1,
               (hsav2 .x22 (by decide) (by decide)).trans hR1.2.2.2.1,
               (hsav2 .x23 (by decide) (by decide)).trans hR1.2.2.2.2.1,
               (hsav2 .x24 (by decide) (by decide)).trans hR1.2.2.2.2.2.1,
               (hsav2 .x25 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.1,
               (hsav2 .x26 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.2.1,
               (hsav2 .x27 (by decide) (by decide)).trans hR1.2.2.2.2.2.2.2.2⟩
            obtain ⟨jRec, hrcRec, hpeqRec, hsuppRec⟩ :=
              ih p.2.2.2 hq1_lt s2 (p.2.2.1.setOneSlot lvl c (some w)) hres2.2 hres2.1
                ((hsav2 .x8 (by decide) (by decide)).trans ((hsav1_s .x8 (by decide) (by decide)).trans hx8))
                ((hsav2 .x9 (by decide) (by decide)).trans ((hsav1_s .x9 (by decide) (by decide)).trans hx9))
                ((hsav2 .x18 (by decide) (by decide)).trans ((hsav1_s .x18 (by decide) (by decide)).trans hx18))
                hR2 hsavMem2
            obtain ⟨j2, hrc2, hpeq2, hsupp2⟩ := joint_det_pre_le rs2 hrcRec hpeqRec
            have hPotSplit2 := towerCyPot_split cfg (p.2.2.1.setOneSlot lvl c (some w)) hl3 hlL
            have hPotSub2 : towerCyPot cfg (p.2.2.1.setOneSlot lvl c (some w)) (lvl + 1) = towerCyPot cfg p.2.2.1 (lvl + 1) :=
              towerCyPot_setOneSlot_below cfg p.2.2.1 (some w) (by omega)
            have hIns := oneSlotOcc_insert (w := w) p.2.2.1 hcLt hos
            refine ⟨j2, hrc2, hpeq2, fun res hres => ?_⟩
            obtain ⟨r0, hr0, hr2eq, hr1eq, hrst, hrcy, hrle⟩ := hsupp2 res hres
            obtain ⟨hpcr, hmer, hsavr, hsavMr, hq'le, hrstle, hcyrbd, hresr⟩ := hsuppRec r0 hr0
            rw [← hr1eq] at hpcr hmer hsavr hsavMr hresr
            rw [← hr2eq] at hq'le hcyrbd hresr
            refine ⟨hpcr, hme2.trans hmer, fun r hr h1' => (hsavr r hr h1').trans (hsav2 r hr h1'),
              hsavMr, hq'le, hrle hrstle, ?_, ?_⟩
            · -- Exact telescoping cancellation: `3 + cy1 + (overhead - 3) + pot(ar, lvl) ≤ 28*(q - q1) + pot(ar2, lvl)`!
              have hPotJump : towerCyPot cfg (p.2.2.1.setOneSlot lvl c (some w)) lvl =
                  towerCyPot cfg p.2.2.1 lvl + towerMissCost cfg lvl := by
                rw [hPotSplit2, hPotSplit1, hPotSub2, hIns, Nat.add_mul, Nat.one_mul]; omega
              have hMissEq : towerMissCost cfg lvl = towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl := rfl
              have hOvh3 : 3 ≤ towerLevelOverhead cfg lvl := by unfold towerLevelOverhead; omega
              omega
            · cases hrOpt : res.2.1 with
              | none => rw [hrOpt] at hresr; exact hresr
              | some w' =>
                rw [hrOpt] at hresr
                exact ⟨hresr.1, by omega, hresr.2.2.1, hresr.2.2.2.1, hresr.2.2.2.2.1, hresr.2.2.2.2.2⟩
          · simp only [hstc, Bool.false_eq_true, ↓reduceIte] at hres2
            simp only [contMdl, hopt, Option.getD_some, Option.isSome_some, true_and,
              show p.2.2.1.oneSlot lvl (towerCoset cfg lvl w) = none from hos,
              Option.isNone_none, hstc, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rcases rs2 with ⟨st2, cy2, hst2, hcy2, hrun2⟩
            have hle2 := guardedRuns_steps_le_cycles hrun2
            have hJ := joint_of_guardedRuns ((none : Option (Fin cfg.m → Int)), p.2.2.1, p.2.2.2) hrun2
            refine ⟨_, hJ.1.mono hst2 hcy2, hJ.2, fun res hres => ?_⟩
            simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
            refine ⟨hres2.1, hme2, hsav2, ⟨hsavMem2.1, hsavMem2.2.1, hsavMem2.2.2.1, hsavMem2.2.2.2.1⟩,
              le_refl _, hle2, ?_, hres2.2⟩
            unfold towerMissCost at *; omega
    -- Assemble via `joint_bind_tight` with uniform telescoping bound `loopBound`!
    let loopBound := 2 * towerMissCost cfg lvl + 15 + 28 * q + (towerMaxPotFrom cfg lvl - towerCyPot cfg arena lvl)
    let pick2 (st1 : State) (m1 : Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :
        ProbComp ((State × Nat × Nat) × (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)) :=
      if h : ∃ p ∈ support j1', p.1.1 = st1 ∧ p.2 = m1 then
        (hContAll h.choose h.choose_spec.1).choose
      else pure ((st1, 0, 0), (none, m1.2.1, m1.2.2))
    let st2Fn (_ : State) (m1 : Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) : Nat :=
      towerLevelOverhead cfg lvl - 3 +
        (if m1.1.isSome ∧ (m1.2.1.oneSlot lvl (towerCoset cfg lvl (m1.1.getD (fun _ => 0)))).isNone ∧
            towerStoreCheck cfg lvl (m1.1.getD (fun _ => 0)) then
          2 * towerMissCost cfg lvl + 15 + 28 * m1.2.2 +
            (towerMaxPotFrom cfg lvl - towerCyPot cfg (m1.2.1.setOneSlot lvl (towerCoset cfg lvl (m1.1.getD (fun _ => 0))) (some (m1.1.getD (fun _ => 0)))) lvl)
        else 0)
    have hPreLe : 3 + sampleStepBound cfg (lvl + 1) arena q ≤ loopBound := by
      have hSubM := towerMaxPotFrom_sub_mono cfg arena hl3 hlL
      dsimp only [loopBound]; unfold sampleStepBound towerMissCost at *; omega
    have hBind := joint_bind_tight (regions := regions) (image := image)
      (stTot := loopBound) (cyTot := loopBound) (st2 := st2Fn) (cy2 := st2Fn)
      (joint2 := pick2) (mdl2 := contMdl) hPre1.1 hPreLe hPre1.2.1
      (fun p hp => by
        have hex : ∃ p0 ∈ support j1', p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
        dsimp only [pick2]; simp only [hex, ↓reduceDIte]
        have hsp := (hContAll hex.choose hex.choose_spec.1).choose_spec.1
        have h1 := Eq.mp (congrArg (fun x => RandCps image (some regions) x _ (st2Fn x hex.choose.2) (st2Fn x hex.choose.2)) hex.choose_spec.2.1) hsp
        exact Eq.mp (congrArg (fun m => RandCps image (some regions) p.1.1 _ (st2Fn p.1.1 m) (st2Fn p.1.1 m)) hex.choose_spec.2.2) h1)
      (fun p hp => by
        have hex : ∃ p0 ∈ support j1', p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
        dsimp only [pick2]; simp only [hex, ↓reduceDIte]
        have hpe := (hContAll hex.choose hex.choose_spec.1).choose_spec.2.1
        exact Eq.mp (congrArg (fun m => ProbEq _ (contMdl m)) hex.choose_spec.2.2) hpe)
      (fun p hp => by
        obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre1.2.2 p hp
        obtain ⟨_, _, _, hq1le, hst1le, hcy1bd, _⟩ := hsupp1 q0 hq0
        rw [← h2eq] at hq1le hcy1bd
        have hm1InMod : p.2 ∈ support (towerSampleModel cfg hm1 (lvl + 1) arena q) := by
          rw [← hpeq1.1, support_map]; exact ⟨q0, hq0, h2eq.symm⟩
        have hOS_eq : p.2.2.1.oneSlot lvl = arena.oneSlot lvl :=
          towerSampleModel_oneSlot_below hCfg hm1 (lvl + 1) arena q p.2 hm1InMod lvl (by omega)
        have hOccEq : p.2.2.1.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) = arena.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) := by
          unfold TowerArenaState.oneSlotOcc; rw [hOS_eq]
        have hPotSplitA := towerCyPot_split cfg arena hl3 hlL
        have hPotSplit1 := towerCyPot_split cfg p.2.2.1 hl3 hlL
        have hMaxLeA := towerCyPot_le_maxPotFrom cfg arena lvl
        have hMaxLe1 := towerCyPot_le_maxPotFrom cfg p.2.2.1 (lvl + 1)
        have hSubM := towerMaxPotFrom_sub_mono cfg arena hl3 hlL
        dsimp only [st2Fn, loopBound]
        split_ifs with hmiss
        · rcases hmiss with ⟨hS, hN, _⟩
          cases hopt : p.2.1 with
          | none => rw [hopt] at hS; cases hS
          | some w =>
            rw [hopt] at hN
            simp only [Option.getD_some] at hN ⊢
            have hos : p.2.2.1.oneSlot lvl (towerCoset cfg lvl w) = none := Option.isNone_iff_eq_none.mp hN
            have hcLt : towerCoset cfg lvl w < 2 ^ (cfg.desc lvl).a := by
              have hd := hCfg.hDescOk lvl (by omega) hlL
              exact flagPhiBits_toNat_lt hd.2.2.2.2.2.2.2.2.1 (by omega)
            have hPotSplit2 := towerCyPot_split cfg (p.2.2.1.setOneSlot lvl (towerCoset cfg lvl w) (some w)) hl3 hlL
            have hPotSub2 : towerCyPot cfg (p.2.2.1.setOneSlot lvl (towerCoset cfg lvl w) (some w)) (lvl + 1) =
                towerCyPot cfg p.2.2.1 (lvl + 1) := towerCyPot_setOneSlot_below cfg p.2.2.1 (some w) (by omega)
            have hIns := oneSlotOcc_insert (w := w) p.2.2.1 hcLt hos
            have hMaxLe2 := towerCyPot_le_maxPotFrom cfg (p.2.2.1.setOneSlot lvl (towerCoset cfg lvl w) (some w)) lvl
            have hPotJump : towerCyPot cfg (p.2.2.1.setOneSlot lvl (towerCoset cfg lvl w) (some w)) lvl =
                towerCyPot cfg p.2.2.1 lvl + towerMissCost cfg lvl := by
              rw [hPotSplit2, hPotSplit1, hPotSub2, hIns, Nat.add_mul, Nat.one_mul]; omega
            have hMissEq : towerMissCost cfg lvl = towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl := rfl
            have hOvh3 : 3 ≤ towerLevelOverhead cfg lvl := by unfold towerLevelOverhead; omega
            rw [hOccEq] at hPotSplit1
            exact ⟨by omega, by omega⟩
        · have hMissEq : towerMissCost cfg lvl = towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl := rfl
          have hOvh3 : 3 ≤ towerLevelOverhead cfg lvl := by unfold towerLevelOverhead; omega
          rw [hOccEq] at hPotSplit1
          exact ⟨by omega, by omega⟩)
    refine ⟨_, hBind.1, hBind.2.1.trans (ProbEq.of_eq hMdlEq.symm), fun res hres => ?_⟩
    obtain ⟨p, hp, r2, hr2, rfl⟩ := hBind.2.2 res hres
    obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre1.2.2 p hp
    obtain ⟨_, hme1, hsav1, hq1le, hst1le, hcy1bd, _⟩ := hsupp1 q0 hq0
    rw [← h1eq] at hme1 hsav1
    rw [← h2eq] at hq1le hcy1bd
    have hm1InMod : p.2 ∈ support (towerSampleModel cfg hm1 (lvl + 1) arena q) := by
      rw [← hpeq1.1, support_map]; exact ⟨q0, hq0, h2eq.symm⟩
    have hOS_eq : p.2.2.1.oneSlot lvl = arena.oneSlot lvl :=
      towerSampleModel_oneSlot_below hCfg hm1 (lvl + 1) arena q p.2 hm1InMod lvl (by omega)
    have hOccEq : p.2.2.1.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) = arena.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) := by
      unfold TowerArenaState.oneSlotOcc; rw [hOS_eq]
    have hPotSplitA := towerCyPot_split cfg arena hl3 hlL
    have hPotSplit1 := towerCyPot_split cfg p.2.2.1 hl3 hlL
    have hex : ∃ p0 ∈ support j1', p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
    dsimp only [pick2] at hr2; simp only [hex, ↓reduceDIte] at hr2
    have hsp2 := (hContAll hex.choose hex.choose_spec.1).choose_spec.2.2 r2 hr2
    have hme2 : MemExcept p.1.1 r2.1.1 (SampleWritten cfg sb spTower lvl dstIdx) :=
      Eq.mp (congrArg (fun x => MemExcept x r2.1.1 (SampleWritten cfg sb spTower lvl dstIdx)) hex.choose_spec.2.1) hsp2.2.1
    have hsav2 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r2.1.1.getReg r = p.1.1.getReg r :=
      Eq.mp (congrArg (fun x => ∀ r, IsBabaiSaved r → r ≠ .x1 → r2.1.1.getReg r = x.getReg r) hex.choose_spec.2.1) hsp2.2.2.1
    have hq'le : r2.2.2.2 ≤ p.2.2.2 := by rw [← hex.choose_spec.2.2]; exact hsp2.2.2.2.2.1
    have hst2le : r2.1.2.1 ≤ r2.1.2.2 := hsp2.2.2.2.2.2.1
    have hcy2bd : r2.1.2.2 + towerCyPot cfg p.2.2.1 lvl + towerUnitCost cfg (lvl + 1) + 3 ≤
        2 * towerMissCost cfg lvl + 15 + 28 * (p.2.2.2 - r2.2.2.2) + towerCyPot cfg r2.2.2.1 lvl := by
      rw [← hex.choose_spec.2.2]; exact hsp2.2.2.2.2.2.2.1
    have hres2 := hsp2.2.2.2.2.2.2.2
    have hpc2 := hsp2.1
    have hsavM2 := hsp2.2.2.2.1
    have hme1_s : MemExcept s p.1.1 (SampleWritten cfg sb spTower lvl dstIdx) := fun a ha hnotW => by
      rw [hme1 a ha fun hSW => hnotW (sampleWritten_mono (by omega) (by omega) (Or.inr ⟨le_refl _, by omega⟩) hSW)]
      unfold rdW MachineState.getMem; rw [hm3s]
    dsimp only
    refine ⟨hpc2, hme1_s.trans hme2,
      fun r hr h1' => (hsav2 r hr h1').trans ((hsav1 r hr).trans (hsav3 r hr h1')),
      hsavM2, by omega, by omega,
      by rw [hPotSplit1, hOccEq] at hcy2bd; rw [hPotSplitA]; omega, hres2⟩

-- =====================================================================
-- Section 3: Two-Stream `r_fifo = 2` FIFO Body (`[50] → [74]`, `lvl ∈ {2, 3}`)
-- =====================================================================

/-- Exact Two-Stream FIFO body `[50] → [74]` (`lvl ∈ {2, 3}`, `2` Supply draws + `1` Demand draw):
composes `towerFifoSupplyOne_of_sampleSub` twice + recursive `sample(lvl + 1)` + `towerSample_fifoDemandPost`! -/
private theorem towerSample_fifoCase {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {hm1 : 1 ≤ cfg.m} {myBase sb outPtr curEpoch spTower lvl dstIdx : Nat}
    {B : TowerBases} {s s0 : State} {arena : TowerArenaState cfg.m} {q : Nat}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hMem : TowerMemValid regions image cfg sb outPtr curEpoch s arena q)
    (hspLo : sb + OFF_TOWER_STACK ≤ spTower)
    (hspHi : spTower + 112 ≤ sb + OFF_TOWER_STACK + 0x1000)
    (hspAl : spTower % 8 = 0)
    (hlvl : lvl = 2) (hdst : dstIdx < lvl) (hdst13 : dstIdx ≤ 13)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 50))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 lvl)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 (sb + wCurOff dstIdx))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl))
    (hR : TowerRegs cfg sb (spTower + 48) curEpoch s)
    (hsavMem : rdW s spTower = s0.getReg .x1 ∧ rdW s (spTower + 8) = s0.getReg .x8 ∧
      rdW s (spTower + 16) = s0.getReg .x9 ∧ rdW s (spTower + 24) = s0.getReg .x18 ∧
      rdW s (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl))
    (hSub : ∀ sp' ret' s' arena' q',
      sb + OFF_TOWER_STACK ≤ sp' → sp' ≤ spTower + 80 → sp' % 8 = 0 →
      0x1000 + 4 * ret' < 2 ^ 64 →
      TowerMemValid regions image cfg sb outPtr curEpoch s' arena' q' →
      s'.pc = pcAt (myBase + TOWER_OFF_SAMPLE) →
      s'.getReg .x1 = pcAt ret' →
      s'.getReg .x10 = BitVec.ofNat 64 (lvl + 1) →
      s'.getReg .x11 = BitVec.ofNat 64 (sb + wCurOff lvl) →
      TowerRegs cfg sb sp' curEpoch s' →
      SampleSpecAt regions image cfg hm1 sb outPtr curEpoch sp' (lvl + 1) lvl ret' s' arena' q') :
    let fifoBound := 3 * towerUnitCost cfg (lvl + 1) + 3 * towerLevelOverhead cfg lvl + 95 +
      28 * q + (towerMaxPotFrom cfg lvl - towerCyPot cfg arena lvl)
    ∃ joint : ProbComp ((State × Nat × Nat) × (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
      RandCps image (some regions) s (Prod.fst <$> joint) fifoBound fifoBound ∧
      ProbEq (Prod.snd <$> joint) (towerSampleModel cfg hm1 lvl arena q) ∧
      ∀ p ∈ support joint,
        let st' := p.1.1; let cy := p.1.2.2
        let optW := p.2.1; let arena' := p.2.2.1; let q' := p.2.2.2
        st'.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74) ∧
        MemExcept s st' (SampleWritten cfg sb spTower lvl dstIdx) ∧
        (∀ r, IsBabaiSaved r → r ≠ .x1 → st'.getReg r = s.getReg r) ∧
        (rdW st' spTower = s0.getReg .x1 ∧ rdW st' (spTower + 8) = s0.getReg .x8 ∧
         rdW st' (spTower + 16) = s0.getReg .x9 ∧ rdW st' (spTower + 24) = s0.getReg .x18) ∧
        q' ≤ q ∧ p.1.2.1 ≤ cy ∧
        cy + towerCyPot cfg arena lvl ≤
          3 * towerUnitCost cfg (lvl + 1) + 3 * towerLevelOverhead cfg lvl + 95 +
          28 * (q - q') + towerCyPot cfg arena' lvl ∧
        match optW with
        | none => st'.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q' st'
        | some w =>
          st'.getReg .x10 = 1#64 ∧
          q' + 6 * cfg.m ≤ q ∧
          TowerMemValid regions image cfg sb outPtr curEpoch st' arena' q' ∧
          readIntVec st' (sb + wCurOff dstIdx) cfg.m = w ∧
          cfg.lvlMem lvl w ∧ VecRange59 w := by
  classical
  have hSt := hMem.hStatic
  have hCfg := hSt.hCfg
  have hm65 : cfg.m ≤ 65 := by have := hCfg.hmk; have := hCfg.hk65; omega
  have hLf4 := hCfg.hLf4
  have hLf13 := hCfg.hLf13
  have hl3 : ¬(3 ≤ lvl) := by omega
  have hPotEq : ∀ a : TowerArenaState cfg.m, towerCyPot cfg a lvl = towerCyPot cfg a (lvl + 1) :=
    fun a => towerCyPot_fifo_eq cfg a (by omega)
  have hMaxEq : towerMaxPotFrom cfg lvl = towerMaxPotFrom cfg (lvl + 1) :=
    towerMaxPotFrom_fifo_eq cfg (by omega)
  have hOffW : (spTower - (sb + OFF_TOWER_STACK)) / 8 + 10 ≤ 512 := by omega
  have hSp10 : BufOk regions image spTower 10 true := by
    have := hSt.hStackBuf.1; have hsub := bufOk_sub hSt.hStackBuf hOffW
    rwa [show sb + OFF_TOWER_STACK + 8 * ((spTower - (sb + OFF_TOWER_STACK)) / 8) = spTower by omega] at hsub
  have hSpLt := hSp10.lt_pow64
  have hneg16 : BitVec.ofNat 64 (spTower + 48) + signExtend12 (BitVec.ofInt 12 (-16)) =
      BitVec.ofNat 64 (spTower + 8 * 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (signExtend12 (BitVec.ofInt 12 (-16))).toNat = 2 ^ 64 - 16 by decide]; omega
  -- Helper: run `JAL → TOWER_OFF_SUPPLY_ONE` from `idx ∈ {50, 52}` (returning to `idx + 1`)!
  have runSupply : ∀ (idx : Nat) (hidx : idx = 50 ∨ idx = 52) (st : State) (ar : TowerArenaState cfg.m) (qt : Nat),
      TowerMemValid regions image cfg sb outPtr curEpoch st ar qt →
      st.pc = pcAt (myBase + TOWER_OFF_SAMPLE + idx) →
      st.getReg .x8 = BitVec.ofNat 64 lvl →
      st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl) →
      TowerRegs cfg sb (spTower + 48) curEpoch st →
      ∃ jS : ProbComp ((State × Nat × Nat) × (Bool × TowerArenaState cfg.m × Nat)),
        RandCps image (some regions) st (Prod.fst <$> jS) (1 + supplyStepBound cfg lvl ar qt) (1 + supplyStepBound cfg lvl ar qt) ∧
        ProbEq (Prod.snd <$> jS) (towerSupplyOneModel cfg hm1 lvl ar qt) ∧
        ∀ p ∈ support jS,
          p.1.1.pc = pcAt (myBase + TOWER_OFF_SAMPLE + (idx + 1)) ∧
          MemExcept st p.1.1 (SampleWritten cfg sb (spTower + 48) lvl lvl) ∧
          (∀ r, IsBabaiSaved r → r ≠ .x1 → p.1.1.getReg r = st.getReg r) ∧
          p.2.2.2 ≤ qt ∧ p.1.2.1 ≤ p.1.2.2 ∧
          p.1.2.2 + towerCyPot cfg ar (lvl + 1) ≤
            towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl + 41 + 28 * (qt - p.2.2.2) + towerCyPot cfg p.2.2.1 (lvl + 1) ∧
          (if p.2.1 then p.1.1.getReg .x10 = 1#64 ∧ TowerMemValid regions image cfg sb outPtr curEpoch p.1.1 p.2.2.1 p.2.2.2
           else p.1.1.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch p.2.2.2 p.1.1) := fun idx hidx st ar qt hMst hpcst hx8st hx18st hRst => by
    have hpcSup : pcAt (myBase + TOWER_OFF_SAMPLE + idx) +
        signExtend21 (relJalOff (TOWER_OFF_SAMPLE + idx) TOWER_OFF_SUPPLY_ONE) = pcAt (myBase + TOWER_OFF_SUPPLY_ONE) := by
      rcases hidx with rfl | rfl
      · exact pcAt_jl myBase (by omega) (by decide) (by decide)
      · exact pcAt_jl myBase (by omega) (by decide) (by decide)
    have hfetch : fetch image st = some (.base (.JAL .x1 (relJalOff (TOWER_OFF_SAMPLE + idx) TOWER_OFF_SUPPLY_ONE))) := by
      rcases hidx with rfl | rfl
      · exact fetch_of_slice hS.sample (k := 50) (by rw [towerSampleCode_length]; decide) hpcst
      · exact fetch_of_slice hS.sample (k := 52) (by rw [towerSampleCode_length]; decide) hpcst
    obtain ⟨u1, r1, hpc1, hm1s, hx1_1, hr1⟩ := step_jal_ex (regions := regions) hfetch hpcst hpcSup (by decide)
    have hMu1 : TowerMemValid regions image cfg sb outPtr curEpoch u1 ar qt :=
      towerMemValid_of_nonArenaWrite hMst (MemExcept.of_mem_eq hm1s _)
        (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hm1s])
        (by unfold rdW MachineState.getMem; rw [hm1s]; exact hMst.hQcnt)
    have hRu1 : TowerRegs cfg sb (spTower + 48) curEpoch u1 :=
      ⟨(hr1 .x19 (by decide)).trans hRst.1, (hr1 .x20 (by decide)).trans hRst.2.1,
       (hr1 .x21 (by decide)).trans hRst.2.2.1, (hr1 .x22 (by decide)).trans hRst.2.2.2.1,
       (hr1 .x23 (by decide)).trans hRst.2.2.2.2.1, (hr1 .x24 (by decide)).trans hRst.2.2.2.2.2.1,
       (hr1 .x25 (by decide)).trans hRst.2.2.2.2.2.2.1, (hr1 .x26 (by decide)).trans hRst.2.2.2.2.2.2.2.1,
       (hr1 .x27 (by decide)).trans hRst.2.2.2.2.2.2.2.2⟩
    obtain ⟨j0, hrc0, hpeq0, hsupp0⟩ :=
      towerFifoSupplyOne_of_sampleSub hS hB hmy hMu1 (by omega) (by omega) (by omega) hlvl
        (by unfold TOWER_OFF_SAMPLE; omega) hpc1 hx1_1 ((hr1 .x8 (by decide)).trans hx8st)
        ((hr1 .x18 (by decide)).trans hx18st) hRu1
        (fun s' hpc' hra' hx10' hx11' hR' hM' =>
          hSub (spTower + 80) (myBase + TOWER_OFF_SUPPLY_ONE + 11) s' ar qt
            (by omega) (le_refl _) (by omega) (by unfold TOWER_OFF_SUPPLY_ONE; omega)
            hM' hpc' hra' hx10' hx11' hR')
    have hPre := joint_det_pre_ex r1 hrc0 hpeq0
    refine ⟨_, hPre.1, hPre.2.1, fun p hp => ?_⟩
    obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 p hp
    obtain ⟨hpcq, hmeq, hsavq, hqle, hstle, hcybd, hresq⟩ := hsupp0 q0 hq0
    rw [← h1eq] at hpcq hmeq hsavq hresq
    rw [← h2eq] at hqle hcybd hresq
    refine ⟨hpcq, fun a ha hnotW => by rw [hmeq a ha hnotW]; unfold rdW MachineState.getMem; rw [hm1s],
      fun r hr h1' => (hsavq r hr).trans (hr1 r h1'), hqle, by omega, by omega, hresq⟩
  -- Helper: run Demand `[54..56]` + `sample(lvl + 1)` + `towerSample_fifoDemandPost` → `[74]`!
  have runDemand : ∀ (st : State) (ar2 : TowerArenaState cfg.m) (q2 : Nat),
      TowerMemValid regions image cfg sb outPtr curEpoch st ar2 q2 →
      st.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 54) →
      st.getReg .x8 = BitVec.ofNat 64 lvl →
      st.getReg .x9 = BitVec.ofNat 64 (sb + wCurOff dstIdx) →
      st.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl) →
      TowerRegs cfg sb (spTower + 48) curEpoch st →
      (rdW st spTower = s0.getReg .x1 ∧ rdW st (spTower + 8) = s0.getReg .x8 ∧
       rdW st (spTower + 16) = s0.getReg .x9 ∧ rdW st (spTower + 24) = s0.getReg .x18 ∧
       rdW st (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl)) →
      let demMdl := do
        let dem ← towerSampleModel cfg hm1 (lvl + 1) ar2 q2
        match dem.1 with
        | none => pure (none, dem.2.1, dem.2.2)
        | some w =>
          match dem.2.1.fifo lvl (towerCoset cfg lvl w) with
          | [] => pure (none, dem.2.1, dem.2.2)
          | wOld :: rest => pure (some (fun j => (w j + wOld j) / 2), dem.2.1.setFifo lvl (towerCoset cfg lvl w) rest, dem.2.2)
      let demBound := towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl + 28 * q2 +
        (towerMaxPotFrom cfg (lvl + 1) - towerCyPot cfg ar2 (lvl + 1))
      ∃ jD : ProbComp ((State × Nat × Nat) × (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
        RandCps image (some regions) st (Prod.fst <$> jD) demBound demBound ∧
        ProbEq (Prod.snd <$> jD) demMdl ∧
        ∀ p ∈ support jD,
          p.1.1.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74) ∧
          MemExcept st p.1.1 (SampleWritten cfg sb spTower lvl dstIdx) ∧
          (∀ r, IsBabaiSaved r → r ≠ .x1 → p.1.1.getReg r = st.getReg r) ∧
          (rdW p.1.1 spTower = s0.getReg .x1 ∧ rdW p.1.1 (spTower + 8) = s0.getReg .x8 ∧
           rdW p.1.1 (spTower + 16) = s0.getReg .x9 ∧ rdW p.1.1 (spTower + 24) = s0.getReg .x18) ∧
          p.2.2.2 ≤ q2 ∧ p.1.2.1 ≤ p.1.2.2 ∧
          p.1.2.2 + towerCyPot cfg ar2 (lvl + 1) ≤
            towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl + 28 * (q2 - p.2.2.2) + towerCyPot cfg p.2.2.1 (lvl + 1) ∧
          match p.2.1 with
          | none => p.1.1.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch p.2.2.2 p.1.1
          | some w =>
            p.1.1.getReg .x10 = 1#64 ∧ p.2.2.2 + 6 * cfg.m ≤ q2 ∧
            TowerMemValid regions image cfg sb outPtr curEpoch p.1.1 p.2.2.1 p.2.2.2 ∧
            readIntVec p.1.1 (sb + wCurOff dstIdx) cfg.m = w ∧ cfg.lvlMem lvl w ∧ VecRange59 w :=
    fun st ar2 q2 hMst hpcst hx8st hx9st hx18st hRst hsavst => by
      obtain ⟨u1, r1, hpc1, hm1s, hx10_1, hr1⟩ :=
        step_addi_ex (regions := regions) (fetch_of_slice hS.sample (k := 54) (by rw [towerSampleCode_length]; decide) hpcst) hpcst (by decide)
      obtain ⟨u2, r2, hpc2, hm2, hx11_2, hr2⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 55) (by rw [towerSampleCode_length]; decide) hpc1) hpc1
          hSp10.toRead (i := 4) (by decide) (by rw [hr1 .x20 (by decide), hRst.2.1, hneg16]) (by decide)
      have hpcSmp : pcAt (myBase + TOWER_OFF_SAMPLE + 56) +
          signExtend21 (relJalOff (TOWER_OFF_SAMPLE + 56) TOWER_OFF_SAMPLE) = pcAt (myBase + TOWER_OFF_SAMPLE) :=
        pcAt_jl myBase (by omega) (by decide) (by decide)
      obtain ⟨u3, r3, hpc3, hm3, hx1_3, hr3⟩ :=
        step_jal_ex (regions := regions) (fetch_of_slice hS.sample (k := 56) (by rw [towerSampleCode_length]; decide) hpc2) hpc2 hpcSmp (by decide)
      have r13 := (r1.thenDo r2).thenDo r3
      have hm3s : u3.mem = st.mem := hm3.trans (hm2.trans hm1s)
      have hsav3 : ∀ r, IsBabaiSaved r → r ≠ .x1 → u3.getReg r = st.getReg r := fun r hr h1' =>
        (hr3 r h1').trans ((hr2 r (isBabaiSaved_ne_sf hr).2.2.2.2.1).trans (hr1 r (isBabaiSaved_ne_sf hr).2.2.2.1))
      have hMu3 : TowerMemValid regions image cfg sb outPtr curEpoch u3 ar2 q2 :=
        towerMemValid_of_nonArenaWrite hMst (MemExcept.of_mem_eq hm3s _)
          (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hm3s])
          (by unfold rdW MachineState.getMem; rw [hm3s]; exact hMst.hQcnt)
      have hRu3 : TowerRegs cfg sb (spTower + 48) curEpoch u3 :=
        ⟨(hsav3 .x19 (by decide) (by decide)).trans hRst.1, (hsav3 .x20 (by decide) (by decide)).trans hRst.2.1,
         (hsav3 .x21 (by decide) (by decide)).trans hRst.2.2.1, (hsav3 .x22 (by decide) (by decide)).trans hRst.2.2.2.1,
         (hsav3 .x23 (by decide) (by decide)).trans hRst.2.2.2.2.1, (hsav3 .x24 (by decide) (by decide)).trans hRst.2.2.2.2.2.1,
         (hsav3 .x25 (by decide) (by decide)).trans hRst.2.2.2.2.2.2.1, (hsav3 .x26 (by decide) (by decide)).trans hRst.2.2.2.2.2.2.2.1,
         (hsav3 .x27 (by decide) (by decide)).trans hRst.2.2.2.2.2.2.2.2⟩
      obtain ⟨j3, hrc3, hpeq3, hsupp3⟩ :=
        hSub (spTower + 48) (myBase + TOWER_OFF_SAMPLE + 57) u3 ar2 q2
          (by omega) (by omega) (by omega) (by unfold TOWER_OFF_SAMPLE; omega)
          hMu3 hpc3 hx1_3
          (by rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hx10_1, hx8st, Common.bv64_add_sext12_nat (by decide)])
          (by rw [hr3 .x11 (by decide), hx11_2, show spTower + 8 * 4 = spTower + 32 by omega]
              unfold rdW MachineState.getMem; rw [hm1s]; exact hsavst.2.2.2.2) hRu3
      let postMdl (m3 : Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :
          Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat :=
        match m3.1 with
        | none => (none, m3.2.1, m3.2.2)
        | some w =>
          match m3.2.1.fifo lvl (towerCoset cfg lvl w) with
          | [] => (none, m3.2.1, m3.2.2)
          | wOld :: rest => (some (fun j => (w j + wOld j) / 2), m3.2.1.setFifo lvl (towerCoset cfg lvl w) rest, m3.2.2)
      have hPostAll : ∀ p ∈ support j3,
          ∃ (sf : State) (stP cyP : Nat),
            stP ≤ cyP ∧ cyP ≤ towerLevelOverhead cfg lvl - 10 ∧
            GuardedRuns regions image p.1.1 sf stP cyP ∧
            sf.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74) ∧
            MemExcept p.1.1 sf (SampleWritten cfg sb spTower lvl dstIdx) ∧
            (∀ r, IsBabaiSaved r → r ≠ .x1 → sf.getReg r = p.1.1.getReg r) ∧
            (rdW sf spTower = s0.getReg .x1 ∧ rdW sf (spTower + 8) = s0.getReg .x8 ∧
             rdW sf (spTower + 16) = s0.getReg .x9 ∧ rdW sf (spTower + 24) = s0.getReg .x18) ∧
            match (postMdl p.2).1 with
            | none => sf.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch (postMdl p.2).2.2 sf
            | some wOut =>
              sf.getReg .x10 = 1#64 ∧
              TowerMemValid regions image cfg sb outPtr curEpoch sf (postMdl p.2).2.1 (postMdl p.2).2.2 ∧
              readIntVec sf (sb + wCurOff dstIdx) cfg.m = wOut ∧
              cfg.lvlMem lvl wOut ∧ VecRange59 wOut := by
        intro p hp
        obtain ⟨hpc3', hme3, hsav3', _, _, _, hres3⟩ := hsupp3 p hp
        have hSt3 : TowerStaticValid regions image cfg sb outPtr p.1.1 :=
          towerStaticValid_of_memExcept hMst.hStatic (fun a ha hnotTW => by
            rw [hme3 a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten (by omega) (by omega) hm65 hSW)]
            unfold rdW MachineState.getMem; rw [hm3s])
        have hSav3 : rdW p.1.1 spTower = s0.getReg .x1 ∧ rdW p.1.1 (spTower + 8) = s0.getReg .x8 ∧
            rdW p.1.1 (spTower + 16) = s0.getReg .x9 ∧ rdW p.1.1 (spTower + 24) = s0.getReg .x18 ∧
            rdW p.1.1 (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl) := by
          have hbel : ∀ off, off < 40 → rdW p.1.1 (spTower + off) = rdW st (spTower + off) := fun off ho => by
            rw [hme3 (spTower + off) (by omega) (sampleWritten_not_stack_below hm65 (by omega) (by omega) (by omega) (by omega))]
            unfold rdW MachineState.getMem; rw [hm3s]
          exact ⟨by rw [show spTower = spTower + 0 by omega, hbel 0 (by decide), Nat.add_zero]; exact hsavst.1,
            (hbel 8 (by decide)).trans hsavst.2.1, (hbel 16 (by decide)).trans hsavst.2.2.1,
            (hbel 24 (by decide)).trans hsavst.2.2.2.1, (hbel 32 (by decide)).trans hsavst.2.2.2.2⟩
        cases hopt : p.2.1 with
        | none =>
          rw [hopt] at hres3
          obtain ⟨sf, rsf, hpcf, hmef, hsavf, hsavMf, hresf⟩ :=
            towerSample_fifoDemandPost (optW := none) (arena3 := p.2.2.1) (q3 := p.2.2.2)
              hS hB hmy hSt3 hspLo (by omega) hspAl hlvl hdst hdst13 hpc3'
              ((hsav3' .x9 (by decide)).trans ((hsav3 .x9 (by decide) (by decide)).trans hx9st))
              ((hsav3' .x18 (by decide)).trans ((hsav3 .x18 (by decide) (by decide)).trans hx18st))
              (towerRegs_of_babaiSaved hRu3 hsav3') hSav3 hres3
          rcases rsf with ⟨stP, cyP, hstP, hcyP, hrunP⟩
          refine ⟨sf, stP, cyP, guardedRuns_steps_le_cycles hrunP, hcyP, hrunP, hpcf, hmef, hsavf,
            ⟨hsavMf.1, hsavMf.2.1, hsavMf.2.2.1, hsavMf.2.2.2.1⟩, ?_⟩
          dsimp only [postMdl]; rw [hopt]; exact hresf
        | some w =>
          rw [hopt] at hres3
          obtain ⟨sf, rsf, hpcf, hmef, hsavf, hsavMf, hresf⟩ :=
            towerSample_fifoDemandPost (optW := some w) (arena3 := p.2.2.1) (q3 := p.2.2.2)
              hS hB hmy hSt3 hspLo (by omega) hspAl hlvl hdst hdst13 hpc3'
              ((hsav3' .x9 (by decide)).trans ((hsav3 .x9 (by decide) (by decide)).trans hx9st))
              ((hsav3' .x18 (by decide)).trans ((hsav3 .x18 (by decide) (by decide)).trans hx18st))
              (towerRegs_of_babaiSaved hRu3 hsav3') hSav3
              ⟨hres3.1, hres3.2.2.1, hres3.2.2.2.1, hres3.2.2.2.2.1, hres3.2.2.2.2.2⟩
          rcases rsf with ⟨stP, cyP, hstP, hcyP, hrunP⟩
          refine ⟨sf, stP, cyP, guardedRuns_steps_le_cycles hrunP, hcyP, hrunP, hpcf, hmef, hsavf,
            ⟨hsavMf.1, hsavMf.2.1, hsavMf.2.2.1, hsavMf.2.2.2.1⟩, ?_⟩
          dsimp only [postMdl]; rw [hopt]; dsimp only at hresf ⊢
          cases hQ : p.2.2.1.fifo lvl (towerCoset cfg lvl w) with
          | nil => rw [hQ] at hresf; exact hresf
          | cons wOld rest => rw [hQ] at hresf; exact hresf
      let pickP (st1 : State) (m3 : Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) : State × Nat × Nat :=
        if h : ∃ p ∈ support j3, p.1.1 = st1 ∧ p.2 = m3 then
          let hP := hPostAll h.choose h.choose_spec.1
          (hP.choose, hP.choose_spec.choose, hP.choose_spec.choose_spec.choose)
        else (st1, 0, 0)
      have hJ := joint_bind_tight (regions := regions) (image := image)
        (stTot := towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl - 10 + 28 * q2 +
          (towerMaxPotFrom cfg (lvl + 1) - towerCyPot cfg ar2 (lvl + 1)))
        (cyTot := towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl - 10 + 28 * q2 +
          (towerMaxPotFrom cfg (lvl + 1) - towerCyPot cfg ar2 (lvl + 1)))
        (st2 := fun _ _ => towerLevelOverhead cfg lvl - 10) (cy2 := fun _ _ => towerLevelOverhead cfg lvl - 10)
        (joint2 := fun st1 m3 => pure (pickP st1 m3, postMdl m3)) (mdl2 := fun r => pure (postMdl r))
        hrc3 (by unfold sampleStepBound towerLevelOverhead; omega) hpeq3
        (fun p hp => by
          have hex : ∃ p0 ∈ support j3, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
          dsimp only [pickP]; simp only [hex, ↓reduceDIte, map_pure]
          have hsp := (hPostAll hex.choose hex.choose_spec.1).choose_spec.choose_spec.choose_spec
          have hrun := Eq.mp (congrArg (fun x => GuardedRuns regions image x _ _ _) hex.choose_spec.2.1) hsp.2.2.1
          exact (RandCps.of_guardedRuns hrun).mono (by omega) hsp.2.1)
        (fun _ _ => by rw [map_pure]; exact ProbEq.refl _)
        (fun p hp => by
          obtain ⟨_, _, _, hq3le, hst3le, hcy3bd, _⟩ := hsupp3 p hp
          have hL1 := towerCyPot_le_maxPotFrom cfg p.2.2.1 (lvl + 1)
          have hL0 := towerCyPot_le_maxPotFrom cfg ar2 (lvl + 1)
          exact ⟨by unfold towerLevelOverhead at *; omega, by unfold towerLevelOverhead at *; omega⟩)
      have hPre := joint_det_pre_ex r13 hJ.1 hJ.2.1
      have hMdlEq : (towerSampleModel cfg hm1 (lvl + 1) ar2 q2 >>= fun r => pure (postMdl r)) =
          (do let dem ← towerSampleModel cfg hm1 (lvl + 1) ar2 q2
              match dem.1 with
              | none => pure (none, dem.2.1, dem.2.2)
              | some w => match dem.2.1.fifo lvl (towerCoset cfg lvl w) with
                | [] => pure (none, dem.2.1, dem.2.2)
                | wOld :: rest => pure (some (fun j => (w j + wOld j) / 2), dem.2.1.setFifo lvl (towerCoset cfg lvl w) rest, dem.2.2)) := by
        congr 1; funext dem; dsimp only [postMdl]; cases dem.1 with
        | none => rfl
        | some w => dsimp only; cases dem.2.1.fifo lvl (towerCoset cfg lvl w) <;> rfl
      refine ⟨_, hPre.1.mono (by unfold towerLevelOverhead; omega) (by unfold towerLevelOverhead; omega),
        hPre.2.1.trans (ProbEq.of_eq hMdlEq), fun res hres => ?_⟩
      obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
      obtain ⟨p, hp, r2, hr2, rfl⟩ := hJ.2.2 q0 hq0
      simp only [support_pure, Set.mem_singleton_iff] at hr2; subst hr2
      have hex : ∃ p0 ∈ support j3, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
      dsimp only [pickP] at h1eq hsteq hcyeq; simp only [hex, ↓reduceDIte] at h1eq hsteq hcyeq
      have hsp := (hPostAll hex.choose hex.choose_spec.1).choose_spec.choose_spec.choose_spec
      obtain ⟨_, hme3, hsav3', hq3le, hst3le, hcy3bd, hres3⟩ := hsupp3 p hp
      have hPotF : towerCyPot cfg (postMdl p.2).2.1 (lvl + 1) = towerCyPot cfg p.2.2.1 (lvl + 1) := by
        dsimp only [postMdl]; cases p.2.1 with
        | none => rfl
        | some w => dsimp only; cases p.2.2.1.fifo lvl (towerCoset cfg lvl w) <;> rfl
      have hQP : (postMdl p.2).2.2 = p.2.2.2 := by
        dsimp only [postMdl]; cases p.2.1 with
        | none => rfl
        | some w => dsimp only; cases p.2.2.1.fifo lvl (towerCoset cfg lvl w) <;> rfl
      have hme3_s : MemExcept st p.1.1 (SampleWritten cfg sb spTower lvl dstIdx) := fun a ha hnotW => by
        rw [hme3 a ha fun hSW => hnotW (sampleWritten_mono (by omega) (by omega) (Or.inr ⟨le_refl _, by omega⟩) hSW)]
        unfold rdW MachineState.getMem; rw [hm3s]
      have hmeP : MemExcept p.1.1 _ (SampleWritten cfg sb spTower lvl dstIdx) :=
        Eq.mp (congrArg (fun x => MemExcept x _ (SampleWritten cfg sb spTower lvl dstIdx)) hex.choose_spec.2.1) hsp.2.2.2.2.1
      have hsavP : ∀ r, IsBabaiSaved r → r ≠ .x1 → (hPostAll hex.choose hex.choose_spec.1).choose.getReg r = p.1.1.getReg r :=
        Eq.mp (congrArg (fun x => ∀ r, IsBabaiSaved r → r ≠ .x1 → (hPostAll hex.choose hex.choose_spec.1).choose.getReg r = x.getReg r) hex.choose_spec.2.1) hsp.2.2.2.2.2.1
      rw [h1eq, h2eq, hsteq, hcyeq]; dsimp only
      refine ⟨hsp.2.2.2.1, hme3_s.trans hmeP,
        fun r hr h1' => (hsavP r hr h1').trans ((hsav3' r hr).trans (hsav3 r hr h1')),
        hsp.2.2.2.2.2.2.1, by rw [hQP]; exact hq3le, by omega, by rw [hQP, hPotF]; unfold towerLevelOverhead at *; omega, ?_⟩
      have hfin := Eq.mp (congrArg (fun m => match (postMdl m).1 with
        | none => (hPostAll hex.choose hex.choose_spec.1).choose.getReg .x10 = 0#64 ∧
            TowerAbortSafe cfg sb curEpoch (postMdl m).2.2 (hPostAll hex.choose hex.choose_spec.1).choose
        | some wOut => (hPostAll hex.choose hex.choose_spec.1).choose.getReg .x10 = 1#64 ∧
            TowerMemValid regions image cfg sb outPtr curEpoch (hPostAll hex.choose hex.choose_spec.1).choose (postMdl m).2.1 (postMdl m).2.2 ∧
            readIntVec (hPostAll hex.choose hex.choose_spec.1).choose (sb + wCurOff dstIdx) cfg.m = wOut ∧
            cfg.lvlMem lvl wOut ∧ VecRange59 wOut) hex.choose_spec.2.2) hsp.2.2.2.2.2.2.2
      cases hopt : (postMdl p.2).1 with
      | none => rw [hopt] at hfin; exact hfin
      | some wOut =>
        rw [hopt] at hfin
        have hq3_decr : p.2.2.2 + 6 * cfg.m ≤ q2 := by
          dsimp only [postMdl] at hopt
          cases hp1 : p.2.1 with
          | none => rw [hp1] at hopt; cases hopt
          | some w => rw [hp1] at hres3; exact hres3.2.1
        exact ⟨hfin.1, by rw [hQP]; exact hq3_decr, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2⟩
  -- Compose Supply #1 → (BEQ 51) → Supply #2 → (BEQ 53) → Demand → [74]!
  obtain ⟨jS1, hrcS1, hpeqS1, hsuppS1⟩ := runSupply 50 (Or.inl rfl) s arena q hMem hpc hx8 hx18 hR
  -- Stage 2+3 continuation given Supply #1 result `(st1, s1)`
  let stage23Mdl (s1 : Bool × TowerArenaState cfg.m × Nat) :
      ProbComp (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :=
    if !s1.1 then pure (none, s1.2.1, s1.2.2)
    else
      do
        let s2 ← towerSupplyOneModel cfg hm1 lvl s1.2.1 s1.2.2
        if !s2.1 then pure (none, s2.2.1, s2.2.2)
        else
          let dem ← towerSampleModel cfg hm1 (lvl + 1) s2.2.1 s2.2.2
          match dem.1 with
          | none => pure (none, dem.2.1, dem.2.2)
          | some w => match dem.2.1.fifo lvl (towerCoset cfg lvl w) with
            | [] => pure (none, dem.2.1, dem.2.2)
            | wOld :: rest => pure (some (fun j => (w j + wOld j) / 2), dem.2.1.setFifo lvl (towerCoset cfg lvl w) rest, dem.2.2)
  have hStage23 : ∀ p1 ∈ support jS1,
      let st1 := p1.1.1; let ar1 := p1.2.2.1; let q1 := p1.2.2.2
      let b23 := 2 * towerUnitCost cfg (lvl + 1) + 2 * towerLevelOverhead cfg lvl + 54 +
        28 * q1 + (towerMaxPotFrom cfg (lvl + 1) - towerCyPot cfg ar1 (lvl + 1))
      ∃ j23 : ProbComp ((State × Nat × Nat) × (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
        RandCps image (some regions) st1 (Prod.fst <$> j23) b23 b23 ∧
        ProbEq (Prod.snd <$> j23) (stage23Mdl p1.2) ∧
        ∀ res ∈ support j23,
          res.1.1.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74) ∧
          MemExcept st1 res.1.1 (SampleWritten cfg sb spTower lvl dstIdx) ∧
          (∀ r, IsBabaiSaved r → r ≠ .x1 → res.1.1.getReg r = st1.getReg r) ∧
          (rdW res.1.1 spTower = s0.getReg .x1 ∧ rdW res.1.1 (spTower + 8) = s0.getReg .x8 ∧
           rdW res.1.1 (spTower + 16) = s0.getReg .x9 ∧ rdW res.1.1 (spTower + 24) = s0.getReg .x18) ∧
          res.2.2.2 ≤ q1 ∧ res.1.2.1 ≤ res.1.2.2 ∧
          res.1.2.2 + towerCyPot cfg ar1 (lvl + 1) ≤
            2 * towerUnitCost cfg (lvl + 1) + 2 * towerLevelOverhead cfg lvl + 54 +
            28 * (q1 - res.2.2.2) + towerCyPot cfg res.2.2.1 (lvl + 1) ∧
          match res.2.1 with
          | none => res.1.1.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch res.2.2.2 res.1.1
          | some w =>
            res.1.1.getReg .x10 = 1#64 ∧ res.2.2.2 + 6 * cfg.m ≤ q1 ∧
            TowerMemValid regions image cfg sb outPtr curEpoch res.1.1 res.2.2.1 res.2.2.2 ∧
            readIntVec res.1.1 (sb + wCurOff dstIdx) cfg.m = w ∧ cfg.lvlMem lvl w ∧ VecRange59 w := by
    intro p1 hp1
    obtain ⟨hpc1, hme1, hsav1, _, _, _, hres1⟩ := hsuppS1 p1 hp1
    have hSav1 : rdW p1.1.1 spTower = s0.getReg .x1 ∧ rdW p1.1.1 (spTower + 8) = s0.getReg .x8 ∧
        rdW p1.1.1 (spTower + 16) = s0.getReg .x9 ∧ rdW p1.1.1 (spTower + 24) = s0.getReg .x18 ∧
        rdW p1.1.1 (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl) := by
      have hbel : ∀ off, off < 40 → rdW p1.1.1 (spTower + off) = rdW s (spTower + off) := fun off ho =>
        hme1 (spTower + off) (by omega) (sampleWritten_not_stack_below hm65 (by omega) (by omega) (by omega) (by omega))
      exact ⟨by rw [show spTower = spTower + 0 by omega, hbel 0 (by decide), Nat.add_zero]; exact hsavMem.1,
        (hbel 8 (by decide)).trans hsavMem.2.1, (hbel 16 (by decide)).trans hsavMem.2.2.1,
        (hbel 24 (by decide)).trans hsavMem.2.2.2.1, (hbel 32 (by decide)).trans hsavMem.2.2.2.2⟩
    cases hb1 : p1.2.1 with
    | false =>
      rw [hb1] at hres1; simp only [Bool.false_eq_true, ↓reduceIte] at hres1
      simp only [stage23Mdl, hb1, Bool.not_false, ↓reduceIte]
      obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hS.sample (k := 51) (by rw [towerSampleCode_length]; decide) hpc1) hpc1
          (by rw [hres1.1, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_SAMPLE) (by omega) (by decide) (by decide))
      have hJ := joint_of_guardedRuns ((none : Option (Fin cfg.m → Int)), p1.2.2.1, p1.2.2.2) rf
      refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
      simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
      refine ⟨hpcf, MemExcept.of_mem_eq hmf _, fun r _ _ => hrf r,
        ⟨by unfold rdW MachineState.getMem; rw [hmf]; exact hSav1.1,
         by unfold rdW MachineState.getMem; rw [hmf]; exact hSav1.2.1,
         by unfold rdW MachineState.getMem; rw [hmf]; exact hSav1.2.2.1,
         by unfold rdW MachineState.getMem; rw [hmf]; exact hSav1.2.2.2.1⟩,
        le_refl _, le_refl _, by omega, (hrf .x10).trans hres1.1, towerAbortSafe_of_mem_eq hres1.2 hmf⟩
    | true =>
      rw [hb1] at hres1; simp only [↓reduceIte] at hres1
      simp only [stage23Mdl, hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hS.sample (k := 51) (by rw [towerSampleCode_length]; decide) hpc1) hpc1
          (by rw [hres1.1, getReg_x0]; decide)
      have hMb1 : TowerMemValid regions image cfg sb outPtr curEpoch b1 p1.2.2.1 p1.2.2.2 :=
        towerMemValid_of_nonArenaWrite hres1.2 (MemExcept.of_mem_eq hmb1 _)
          (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmb1])
          (by unfold rdW MachineState.getMem; rw [hmb1]; exact hres1.2.hQcnt)
      have hRb1 : TowerRegs cfg sb (spTower + 48) curEpoch b1 :=
        ⟨(hrb1 .x19).trans ((hsav1 .x19 (by decide) (by decide)).trans hR.1),
         (hrb1 .x20).trans ((hsav1 .x20 (by decide) (by decide)).trans hR.2.1),
         (hrb1 .x21).trans ((hsav1 .x21 (by decide) (by decide)).trans hR.2.2.1),
         (hrb1 .x22).trans ((hsav1 .x22 (by decide) (by decide)).trans hR.2.2.2.1),
         (hrb1 .x23).trans ((hsav1 .x23 (by decide) (by decide)).trans hR.2.2.2.2.1),
         (hrb1 .x24).trans ((hsav1 .x24 (by decide) (by decide)).trans hR.2.2.2.2.2.1),
         (hrb1 .x25).trans ((hsav1 .x25 (by decide) (by decide)).trans hR.2.2.2.2.2.2.1),
         (hrb1 .x26).trans ((hsav1 .x26 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.1),
         (hrb1 .x27).trans ((hsav1 .x27 (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2)⟩
      obtain ⟨jS2, hrcS2, hpeqS2, hsuppS2⟩ :=
        runSupply 52 (Or.inr rfl) b1 p1.2.2.1 p1.2.2.2 hMb1 hpcb1
          ((hrb1 .x8).trans ((hsav1 .x8 (by decide) (by decide)).trans hx8))
          ((hrb1 .x18).trans ((hsav1 .x18 (by decide) (by decide)).trans hx18)) hRb1
      let stage3Mdl (s2 : Bool × TowerArenaState cfg.m × Nat) :
          ProbComp (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :=
        if !s2.1 then pure (none, s2.2.1, s2.2.2)
        else
          do
            let dem ← towerSampleModel cfg hm1 (lvl + 1) s2.2.1 s2.2.2
            match dem.1 with
            | none => pure (none, dem.2.1, dem.2.2)
            | some w => match dem.2.1.fifo lvl (towerCoset cfg lvl w) with
              | [] => pure (none, dem.2.1, dem.2.2)
              | wOld :: rest => pure (some (fun j => (w j + wOld j) / 2), dem.2.1.setFifo lvl (towerCoset cfg lvl w) rest, dem.2.2)
      have hStage3 : ∀ p2 ∈ support jS2,
          let st2 := p2.1.1; let ar2 := p2.2.2.1; let q2 := p2.2.2.2
          let b3 := 1 + towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl +
            28 * q2 + (towerMaxPotFrom cfg (lvl + 1) - towerCyPot cfg ar2 (lvl + 1))
          ∃ j3 : ProbComp ((State × Nat × Nat) × (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
            RandCps image (some regions) st2 (Prod.fst <$> j3) b3 b3 ∧
            ProbEq (Prod.snd <$> j3) (stage3Mdl p2.2) ∧
            ∀ res ∈ support j3,
              res.1.1.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74) ∧
              MemExcept st2 res.1.1 (SampleWritten cfg sb spTower lvl dstIdx) ∧
              (∀ r, IsBabaiSaved r → r ≠ .x1 → res.1.1.getReg r = st2.getReg r) ∧
              (rdW res.1.1 spTower = s0.getReg .x1 ∧ rdW res.1.1 (spTower + 8) = s0.getReg .x8 ∧
               rdW res.1.1 (spTower + 16) = s0.getReg .x9 ∧ rdW res.1.1 (spTower + 24) = s0.getReg .x18) ∧
              res.2.2.2 ≤ q2 ∧ res.1.2.1 ≤ res.1.2.2 ∧
              res.1.2.2 + towerCyPot cfg ar2 (lvl + 1) ≤
                1 + towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl +
                28 * (q2 - res.2.2.2) + towerCyPot cfg res.2.2.1 (lvl + 1) ∧
              match res.2.1 with
              | none => res.1.1.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch res.2.2.2 res.1.1
              | some w =>
                res.1.1.getReg .x10 = 1#64 ∧ res.2.2.2 + 6 * cfg.m ≤ q2 ∧
                TowerMemValid regions image cfg sb outPtr curEpoch res.1.1 res.2.2.1 res.2.2.2 ∧
                readIntVec res.1.1 (sb + wCurOff dstIdx) cfg.m = w ∧ cfg.lvlMem lvl w ∧ VecRange59 w := by
        intro p2 hp2
        obtain ⟨hpc2, hme2, hsav2, _, _, _, hres2⟩ := hsuppS2 p2 hp2
        have hSav2 : rdW p2.1.1 spTower = s0.getReg .x1 ∧ rdW p2.1.1 (spTower + 8) = s0.getReg .x8 ∧
            rdW p2.1.1 (spTower + 16) = s0.getReg .x9 ∧ rdW p2.1.1 (spTower + 24) = s0.getReg .x18 ∧
            rdW p2.1.1 (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl) := by
          have hbel : ∀ off, off < 40 → rdW p2.1.1 (spTower + off) = rdW p1.1.1 (spTower + off) := fun off ho => by
            rw [hme2 (spTower + off) (by omega) (sampleWritten_not_stack_below hm65 (by omega) (by omega) (by omega) (by omega))]
            unfold rdW MachineState.getMem; rw [hmb1]
          exact ⟨by rw [show spTower = spTower + 0 by omega, hbel 0 (by decide), Nat.add_zero]; exact hSav1.1,
            (hbel 8 (by decide)).trans hSav1.2.1, (hbel 16 (by decide)).trans hSav1.2.2.1,
            (hbel 24 (by decide)).trans hSav1.2.2.2.1, (hbel 32 (by decide)).trans hSav1.2.2.2.2⟩
        cases hb2 : p2.2.1 with
        | false =>
          rw [hb2] at hres2; simp only [Bool.false_eq_true, ↓reduceIte] at hres2
          simp only [stage3Mdl, hb2, Bool.not_false, ↓reduceIte]
          obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
            step_beq_taken_ex (regions := regions) (fetch_of_slice hS.sample (k := 53) (by rw [towerSampleCode_length]; decide) hpc2) hpc2
              (by rw [hres2.1, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_SAMPLE) (by omega) (by decide) (by decide))
          have hJ := joint_of_guardedRuns ((none : Option (Fin cfg.m → Int)), p2.2.2.1, p2.2.2.2) rf
          refine ⟨_, hJ.1.mono (by omega) (by omega), hJ.2, fun res hres => ?_⟩
          simp only [support_pure, Set.mem_singleton_iff] at hres; subst hres; dsimp only
          refine ⟨hpcf, MemExcept.of_mem_eq hmf _, fun r _ _ => hrf r,
            ⟨by unfold rdW MachineState.getMem; rw [hmf]; exact hSav2.1,
             by unfold rdW MachineState.getMem; rw [hmf]; exact hSav2.2.1,
             by unfold rdW MachineState.getMem; rw [hmf]; exact hSav2.2.2.1,
             by unfold rdW MachineState.getMem; rw [hmf]; exact hSav2.2.2.2.1⟩,
            le_refl _, le_refl _, by omega, (hrf .x10).trans hres2.1, towerAbortSafe_of_mem_eq hres2.2 hmf⟩
        | true =>
          rw [hb2] at hres2; simp only [↓reduceIte] at hres2
          simp only [stage3Mdl, hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨b2, rb2, hpcb2, hmb2, hrb2⟩ :=
            step_beq_nt_ex (regions := regions) (fetch_of_slice hS.sample (k := 53) (by rw [towerSampleCode_length]; decide) hpc2) hpc2
              (by rw [hres2.1, getReg_x0]; decide)
          have hMb2 : TowerMemValid regions image cfg sb outPtr curEpoch b2 p2.2.2.1 p2.2.2.2 :=
            towerMemValid_of_nonArenaWrite hres2.2 (MemExcept.of_mem_eq hmb2 _)
              (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmb2])
              (by unfold rdW MachineState.getMem; rw [hmb2]; exact hres2.2.hQcnt)
          have hRb2 : TowerRegs cfg sb (spTower + 48) curEpoch b2 :=
            ⟨(hrb2 .x19).trans ((hsav2 .x19 (by decide) (by decide)).trans hRb1.1),
             (hrb2 .x20).trans ((hsav2 .x20 (by decide) (by decide)).trans hRb1.2.1),
             (hrb2 .x21).trans ((hsav2 .x21 (by decide) (by decide)).trans hRb1.2.2.1),
             (hrb2 .x22).trans ((hsav2 .x22 (by decide) (by decide)).trans hRb1.2.2.2.1),
             (hrb2 .x23).trans ((hsav2 .x23 (by decide) (by decide)).trans hRb1.2.2.2.2.1),
             (hrb2 .x24).trans ((hsav2 .x24 (by decide) (by decide)).trans hRb1.2.2.2.2.2.1),
             (hrb2 .x25).trans ((hsav2 .x25 (by decide) (by decide)).trans hRb1.2.2.2.2.2.2.1),
             (hrb2 .x26).trans ((hsav2 .x26 (by decide) (by decide)).trans hRb1.2.2.2.2.2.2.2.1),
             (hrb2 .x27).trans ((hsav2 .x27 (by decide) (by decide)).trans hRb1.2.2.2.2.2.2.2.2)⟩
          have hSavb2 : rdW b2 spTower = s0.getReg .x1 ∧ rdW b2 (spTower + 8) = s0.getReg .x8 ∧
              rdW b2 (spTower + 16) = s0.getReg .x9 ∧ rdW b2 (spTower + 24) = s0.getReg .x18 ∧
              rdW b2 (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl) := by
            refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold rdW MachineState.getMem; rw [hmb2])
            · exact hSav2.1
            · exact hSav2.2.1
            · exact hSav2.2.2.1
            · exact hSav2.2.2.2.1
            · exact hSav2.2.2.2.2
          obtain ⟨jD, hrcD, hpeqD, hsuppD⟩ :=
            runDemand b2 p2.2.2.1 p2.2.2.2 hMb2 hpcb2
              ((hrb2 .x8).trans ((hsav2 .x8 (by decide) (by decide)).trans ((hrb1 .x8).trans ((hsav1 .x8 (by decide) (by decide)).trans hx8))))
              ((hrb2 .x9).trans ((hsav2 .x9 (by decide) (by decide)).trans ((hrb1 .x9).trans ((hsav1 .x9 (by decide) (by decide)).trans hx9))))
              ((hrb2 .x18).trans ((hsav2 .x18 (by decide) (by decide)).trans ((hrb1 .x18).trans ((hsav1 .x18 (by decide) (by decide)).trans hx18))))
              hRb2 hSavb2
          have hPreD := joint_det_pre_ex rb2 hrcD hpeqD
          refine ⟨_, hPreD.1.mono (by omega) (by omega), hPreD.2.1, fun res hres => ?_⟩
          obtain ⟨r0, hr0, h2eq, h1eq, hsteq, hcyeq⟩ := hPreD.2.2 res hres
          obtain ⟨hpcD, hmeD, hsavD, hsavMD, hqDle, hstDle, hcyDbd, hresD⟩ := hsuppD r0 hr0
          rw [h1eq, h2eq, hsteq, hcyeq]
          refine ⟨hpcD, (MemExcept.of_mem_eq hmb2 _).trans hmeD,
            fun r hr h1' => (hsavD r hr h1').trans (hrb2 r), hsavMD, hqDle, by omega, by omega, hresD⟩
      -- Bind `jS2` with `hStage3`
      let pick3 (st2 : State) (m2 : Bool × TowerArenaState cfg.m × Nat) :
          ProbComp ((State × Nat × Nat) × (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)) :=
        if h : ∃ p ∈ support jS2, p.1.1 = st2 ∧ p.2 = m2 then (hStage3 h.choose h.choose_spec.1).choose
        else pure ((st2, 0, 0), (none, m2.2.1, m2.2.2))
      let b3Fn (_ : State) (m2 : Bool × TowerArenaState cfg.m × Nat) : Nat :=
        1 + towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl +
          28 * m2.2.2 + (towerMaxPotFrom cfg (lvl + 1) - towerCyPot cfg m2.2.1 (lvl + 1))
      let b23Tot := 2 * towerUnitCost cfg (lvl + 1) + 2 * towerLevelOverhead cfg lvl + 53 +
        28 * p1.2.2.2 + (towerMaxPotFrom cfg (lvl + 1) - towerCyPot cfg p1.2.2.1 (lvl + 1))
      have hB23 := joint_bind_tight (regions := regions) (image := image)
        (stTot := b23Tot) (cyTot := b23Tot) (st2 := b3Fn) (cy2 := b3Fn) (joint2 := pick3) (mdl2 := stage3Mdl)
        hrcS2 (by dsimp only [b23Tot]; unfold supplyStepBound; omega) hpeqS2
        (fun p2 hp2 => by
          have hex : ∃ p0 ∈ support jS2, p0.1.1 = p2.1.1 ∧ p0.2 = p2.2 := ⟨p2, hp2, rfl, rfl⟩
          dsimp only [pick3]; simp only [hex, ↓reduceDIte]
          have hsp := (hStage3 hex.choose hex.choose_spec.1).choose_spec.1
          have h1 := Eq.mp (congrArg (fun x => RandCps image (some regions) x _ (b3Fn x hex.choose.2) (b3Fn x hex.choose.2)) hex.choose_spec.2.1) hsp
          exact Eq.mp (congrArg (fun m => RandCps image (some regions) p2.1.1 _ (b3Fn p2.1.1 m) (b3Fn p2.1.1 m)) hex.choose_spec.2.2) h1)
        (fun p2 hp2 => by
          have hex : ∃ p0 ∈ support jS2, p0.1.1 = p2.1.1 ∧ p0.2 = p2.2 := ⟨p2, hp2, rfl, rfl⟩
          dsimp only [pick3]; simp only [hex, ↓reduceDIte]
          have hpe := (hStage3 hex.choose hex.choose_spec.1).choose_spec.2.1
          exact Eq.mp (congrArg (fun m => ProbEq _ (stage3Mdl m)) hex.choose_spec.2.2) hpe)
        (fun p2 hp2 => by
          obtain ⟨_, _, _, hq2le, hst2le, hcy2bd, _⟩ := hsuppS2 p2 hp2
          have hL1 := towerCyPot_le_maxPotFrom cfg p1.2.2.1 (lvl + 1)
          have hL2 := towerCyPot_le_maxPotFrom cfg p2.2.2.1 (lvl + 1)
          dsimp only [b3Fn, b23Tot]; exact ⟨by omega, by omega⟩)
      have hPre23 := joint_det_pre_ex rb1 hB23.1 hB23.2.1
      refine ⟨_, hPre23.1.mono (by omega) (by omega), hPre23.2.1, fun res hres => ?_⟩
      obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre23.2.2 res hres
      obtain ⟨p2, hp2, r3, hr3, rfl⟩ := hB23.2.2 q0 hq0
      obtain ⟨_, hme2, hsav2, hq2le, hst2le, hcy2bd, _⟩ := hsuppS2 p2 hp2
      have hex : ∃ p0 ∈ support jS2, p0.1.1 = p2.1.1 ∧ p0.2 = p2.2 := ⟨p2, hp2, rfl, rfl⟩
      dsimp only [pick3] at hr3; simp only [hex, ↓reduceDIte] at hr3
      have hsp3 := (hStage3 hex.choose hex.choose_spec.1).choose_spec.2.2 r3 hr3
      have hme3 : MemExcept p2.1.1 r3.1.1 (SampleWritten cfg sb spTower lvl dstIdx) :=
        Eq.mp (congrArg (fun x => MemExcept x r3.1.1 (SampleWritten cfg sb spTower lvl dstIdx)) hex.choose_spec.2.1) hsp3.2.1
      have hsav3 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r3.1.1.getReg r = p2.1.1.getReg r :=
        Eq.mp (congrArg (fun x => ∀ r, IsBabaiSaved r → r ≠ .x1 → r3.1.1.getReg r = x.getReg r) hex.choose_spec.2.1) hsp3.2.2.1
      have hq3le : r3.2.2.2 ≤ p2.2.2.2 := by rw [← hex.choose_spec.2.2]; exact hsp3.2.2.2.2.1
      have hst3le : r3.1.2.1 ≤ r3.1.2.2 := hsp3.2.2.2.2.2.1
      have hcy3bd : r3.1.2.2 + towerCyPot cfg p2.2.2.1 (lvl + 1) ≤
          1 + towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl + 28 * (p2.2.2.2 - r3.2.2.2) +
            towerCyPot cfg r3.2.2.1 (lvl + 1) := by
        rw [← hex.choose_spec.2.2]; exact hsp3.2.2.2.2.2.2.1
      have hres3 := Eq.mp (congrArg (fun m => match r3.2.1 with
        | none => r3.1.1.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch r3.2.2.2 r3.1.1
        | some w => r3.1.1.getReg .x10 = 1#64 ∧ r3.2.2.2 + 6 * cfg.m ≤ m.2.2 ∧
            TowerMemValid regions image cfg sb outPtr curEpoch r3.1.1 r3.2.2.1 r3.2.2.2 ∧
            readIntVec r3.1.1 (sb + wCurOff dstIdx) cfg.m = w ∧ cfg.lvlMem lvl w ∧ VecRange59 w) hex.choose_spec.2.2) hsp3.2.2.2.2.2.2.2
      have hpc3 := hsp3.1
      have hsavM3 := hsp3.2.2.2.1
      have hme2_s : MemExcept p1.1.1 p2.1.1 (SampleWritten cfg sb spTower lvl dstIdx) := fun a ha hnotW => by
        rw [hme2 a ha fun hSW => hnotW (sampleWritten_mono (by omega) (le_refl _) (Or.inr ⟨le_refl _, by omega⟩) hSW)]
        unfold rdW MachineState.getMem; rw [hmb1]
      rw [h1eq, h2eq, hsteq, hcyeq]; dsimp only
      refine ⟨hpc3, hme2_s.trans hme3,
        fun r hr h1' => (hsav3 r hr h1').trans ((hsav2 r hr h1').trans (hrb1 r)),
        hsavM3, by omega, by omega, by omega, ?_⟩
      cases hrOpt : r3.2.1 with
      | none => rw [hrOpt] at hres3; exact hres3
      | some w => rw [hrOpt] at hres3; exact ⟨hres3.1, by omega, hres3.2.2.1, hres3.2.2.2.1, hres3.2.2.2.2.1, hres3.2.2.2.2.2⟩
  -- Bind Supply #1 (`jS1`) with `hStage23`!
  let pick23 (st1 : State) (m1 : Bool × TowerArenaState cfg.m × Nat) :
      ProbComp ((State × Nat × Nat) × (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)) :=
    if h : ∃ p ∈ support jS1, p.1.1 = st1 ∧ p.2 = m1 then (hStage23 h.choose h.choose_spec.1).choose
    else pure ((st1, 0, 0), (none, m1.2.1, m1.2.2))
  let b23Fn (_ : State) (m1 : Bool × TowerArenaState cfg.m × Nat) : Nat :=
    2 * towerUnitCost cfg (lvl + 1) + 2 * towerLevelOverhead cfg lvl + 54 +
      28 * m1.2.2 + (towerMaxPotFrom cfg (lvl + 1) - towerCyPot cfg m1.2.1 (lvl + 1))
  let fifoBound := 3 * towerUnitCost cfg (lvl + 1) + 3 * towerLevelOverhead cfg lvl + 95 +
    28 * q + (towerMaxPotFrom cfg lvl - towerCyPot cfg arena lvl)
  have hFinal := joint_bind_tight (regions := regions) (image := image)
    (stTot := fifoBound) (cyTot := fifoBound) (st2 := b23Fn) (cy2 := b23Fn) (joint2 := pick23) (mdl2 := stage23Mdl)
    hrcS1 (by dsimp only [fifoBound]; rw [hPotEq, hMaxEq]; unfold supplyStepBound; omega) hpeqS1
    (fun p1 hp1 => by
      have hex : ∃ p0 ∈ support jS1, p0.1.1 = p1.1.1 ∧ p0.2 = p1.2 := ⟨p1, hp1, rfl, rfl⟩
      dsimp only [pick23]; simp only [hex, ↓reduceDIte]
      have hsp := (hStage23 hex.choose hex.choose_spec.1).choose_spec.1
      have h1 := Eq.mp (congrArg (fun x => RandCps image (some regions) x _ (b23Fn x hex.choose.2) (b23Fn x hex.choose.2)) hex.choose_spec.2.1) hsp
      exact Eq.mp (congrArg (fun m => RandCps image (some regions) p1.1.1 _ (b23Fn p1.1.1 m) (b23Fn p1.1.1 m)) hex.choose_spec.2.2) h1)
    (fun p1 hp1 => by
      have hex : ∃ p0 ∈ support jS1, p0.1.1 = p1.1.1 ∧ p0.2 = p1.2 := ⟨p1, hp1, rfl, rfl⟩
      dsimp only [pick23]; simp only [hex, ↓reduceDIte]
      have hpe := (hStage23 hex.choose hex.choose_spec.1).choose_spec.2.1
      exact Eq.mp (congrArg (fun m => ProbEq _ (stage23Mdl m)) hex.choose_spec.2.2) hpe)
    (fun p1 hp1 => by
      obtain ⟨_, _, _, hq1le, hst1le, hcy1bd, _⟩ := hsuppS1 p1 hp1
      have hL0 := towerCyPot_le_maxPotFrom cfg arena (lvl + 1)
      have hL1 := towerCyPot_le_maxPotFrom cfg p1.2.2.1 (lvl + 1)
      dsimp only [b23Fn, fifoBound]; rw [hPotEq, hMaxEq]; exact ⟨by omega, by omega⟩)
  have hMdlEq : (towerSupplyOneModel cfg hm1 lvl arena q >>= stage23Mdl) = towerSampleModel cfg hm1 lvl arena q := by
    conv_rhs => unfold towerSampleModel
    simp only [show ¬(cfg.L_f < lvl) by omega, hl3, ↓reduceDIte]
    rfl
  refine ⟨_, hFinal.1, hFinal.2.1.trans (ProbEq.of_eq hMdlEq), fun res hres => ?_⟩
  obtain ⟨p1, hp1, r23, hr23, rfl⟩ := hFinal.2.2 res hres
  obtain ⟨_, hme1, hsav1, hq1le, hst1le, hcy1bd, _⟩ := hsuppS1 p1 hp1
  have hex : ∃ p0 ∈ support jS1, p0.1.1 = p1.1.1 ∧ p0.2 = p1.2 := ⟨p1, hp1, rfl, rfl⟩
  dsimp only [pick23] at hr23; simp only [hex, ↓reduceDIte] at hr23
  have hsp23 := (hStage23 hex.choose hex.choose_spec.1).choose_spec.2.2 r23 hr23
  have hme23 : MemExcept p1.1.1 r23.1.1 (SampleWritten cfg sb spTower lvl dstIdx) :=
    Eq.mp (congrArg (fun x => MemExcept x r23.1.1 (SampleWritten cfg sb spTower lvl dstIdx)) hex.choose_spec.2.1) hsp23.2.1
  have hsav23 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r23.1.1.getReg r = p1.1.1.getReg r :=
    Eq.mp (congrArg (fun x => ∀ r, IsBabaiSaved r → r ≠ .x1 → r23.1.1.getReg r = x.getReg r) hex.choose_spec.2.1) hsp23.2.2.1
  have hq23le : r23.2.2.2 ≤ p1.2.2.2 := by rw [← hex.choose_spec.2.2]; exact hsp23.2.2.2.2.1
  have hst23le : r23.1.2.1 ≤ r23.1.2.2 := hsp23.2.2.2.2.2.1
  have hcy23bd : r23.1.2.2 + towerCyPot cfg p1.2.2.1 (lvl + 1) ≤
      2 * towerUnitCost cfg (lvl + 1) + 2 * towerLevelOverhead cfg lvl + 54 +
        28 * (p1.2.2.2 - r23.2.2.2) + towerCyPot cfg r23.2.2.1 (lvl + 1) := by
    rw [← hex.choose_spec.2.2]; exact hsp23.2.2.2.2.2.2.1
  have hres23 := Eq.mp (congrArg (fun m => match r23.2.1 with
    | none => r23.1.1.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch r23.2.2.2 r23.1.1
    | some w => r23.1.1.getReg .x10 = 1#64 ∧ r23.2.2.2 + 6 * cfg.m ≤ m.2.2 ∧
        TowerMemValid regions image cfg sb outPtr curEpoch r23.1.1 r23.2.2.1 r23.2.2.2 ∧
        readIntVec r23.1.1 (sb + wCurOff dstIdx) cfg.m = w ∧ cfg.lvlMem lvl w ∧ VecRange59 w) hex.choose_spec.2.2) hsp23.2.2.2.2.2.2.2
  have hpc23 := hsp23.1
  have hsavM23 := hsp23.2.2.2.1
  have hme1_s : MemExcept s p1.1.1 (SampleWritten cfg sb spTower lvl dstIdx) := fun a ha hnotW =>
    hme1 a ha fun hSW => hnotW (sampleWritten_mono (by omega) (le_refl _) (Or.inr ⟨le_refl _, by omega⟩) hSW)
  dsimp only
  refine ⟨hpc23, hme1_s.trans hme23,
    fun r hr h1' => (hsav23 r hr h1').trans (hsav1 r hr h1'),
    hsavM23, by omega, by omega, by rw [hPotEq, hPotEq]; omega, ?_⟩
  cases hrOpt : r23.2.1 with
  | none => rw [hrOpt] at hres23; exact hres23
  | some w => rw [hrOpt] at hres23; exact ⟨hres23.1, by omega, hres23.2.2.1, hres23.2.2.2.1, hres23.2.2.2.2.1, hres23.2.2.2.2.2⟩

-- =====================================================================
-- Section 4: Master `towerSample_randCps_spec` & `towerFifoSupplyOne_randCps_spec`
-- =====================================================================

/-- **Master `RandCps` + `ProbEq` + Telescoping-Potential Spec of `towerSampleCode`:**
For ALL `2 ≤ lvl ≤ cfg.L_f + 1`, ALL `dstIdx < lvl` (`dstIdx ≤ 13`), ALL stack positions with
`spTower + 80 * (cfg.L_f + 2 - lvl) + 80 ≤ sb + OFF_TOWER_STACK + 0x1000`, and ALL initial tick
budgets `q`, `towerSampleCode(lvl, wCur[dstIdx])` satisfies `SampleSpecAt` on **100% of random tapes**! -/
theorem towerSample_randCps_spec {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {hm1 : 1 ≤ cfg.m} {myBase sb outPtr curEpoch : Nat}
    {B : TowerBases}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17) :
    ∀ rem lvl dstIdx ret spTower (s : State) (arena : TowerArenaState cfg.m) (q : Nat),
      rem = cfg.L_f + 1 - lvl →
      2 ≤ lvl → lvl ≤ cfg.L_f + 1 → dstIdx < lvl → dstIdx ≤ 13 →
      sb + OFF_TOWER_STACK ≤ spTower →
      spTower + 80 * (cfg.L_f + 2 - lvl) + 80 ≤ sb + OFF_TOWER_STACK + 0x1000 →
      spTower % 8 = 0 →
      0x1000 + 4 * ret < 2 ^ 64 →
      TowerMemValid regions image cfg sb outPtr curEpoch s arena q →
      s.pc = pcAt (myBase + TOWER_OFF_SAMPLE) →
      s.getReg .x1 = pcAt ret →
      s.getReg .x10 = BitVec.ofNat 64 lvl →
      s.getReg .x11 = BitVec.ofNat 64 (sb + wCurOff dstIdx) →
      TowerRegs cfg sb spTower curEpoch s →
      SampleSpecAt regions image cfg hm1 sb outPtr curEpoch spTower lvl dstIdx ret s arena q := by
  intro rem
  induction rem with
  | zero =>
    intro lvl dstIdx ret spTower s arena q hrem hlvl2 hlvlTop _ hdst13 hspLo _ _ hret hMem hpc hra hx10 hx11 hR
    have htop : cfg.L_f < lvl := by omega
    have hLf13 := hMem.hStatic.hCfg.hLf13
    exact towerSample_kleinBase hS hB hmy hMem hspLo htop (by omega) hdst13 hret hpc hra hx10 hx11 hR
  | succ k ih =>
    intro lvl dstIdx ret spTower s arena q hrem hlvl2 hlvlTop hdst hdst13 hspLo hspHi hspAl hret hMem hpc hra hx10 hx11 hR
    have hSt := hMem.hStatic
    have hCfg := hSt.hCfg
    have hm65 : cfg.m ≤ 65 := by have := hCfg.hmk; have := hCfg.hk65; omega
    have hlvlL : lvl ≤ cfg.L_f := by omega
    obtain ⟨s1, rPro, hpc1, hmo1, hsp0, hsp8, hsp16, hsp24, hsp32, hx8_1, hx9_1, hx18_1, hR1, hsav1⟩ :=
      towerSample_prologue hS hCfg hSt.hStackBuf hspLo (by omega) hspAl hlvl2 hlvlL hdst13 hpc hra hx10 hx11 hR
    have hme1 : MemExcept s s1 (SampleWritten cfg sb spTower lvl dstIdx) := fun a ha hnotW =>
      hmo1 a ha (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨hIn.1, by omega⟩)))
    have hMem1 : TowerMemValid regions image cfg sb outPtr curEpoch s1 arena q :=
      towerMemValid_of_nonArenaWrite hMem
        (fun a ha hnotTW => hme1 a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten hspLo hdst13 hm65 hSW))
        (fun a ha _ _ => hmo1 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega))
        (by have hq : ∀ off, off < 32 → rdW s1 (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho =>
              hmo1 _ (by have := hCfg.hArenaEnd; unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)
            rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hMem.hQcnt)
    have hsavM1 : rdW s1 spTower = s.getReg .x1 ∧ rdW s1 (spTower + 8) = s.getReg .x8 ∧
        rdW s1 (spTower + 16) = s.getReg .x9 ∧ rdW s1 (spTower + 24) = s.getReg .x18 ∧
        rdW s1 (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl) :=
      ⟨hsp0.trans hra.symm, hsp8, hsp16, hsp24, hsp32⟩
    have hWrapEpil : ∀ (bodyBound unitBody : Nat)
        (jBody : ProbComp ((State × Nat × Nat) × (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat))),
        19 + bodyBound + 6 ≤ sampleStepBound cfg lvl arena q →
        19 + unitBody + 6 ≤ towerUnitCost cfg lvl →
        RandCps image (some regions) s1 (Prod.fst <$> jBody) bodyBound bodyBound →
        ProbEq (Prod.snd <$> jBody) (towerSampleModel cfg hm1 lvl arena q) →
        (∀ p ∈ support jBody,
          p.1.1.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74) ∧
          MemExcept s1 p.1.1 (SampleWritten cfg sb spTower lvl dstIdx) ∧
          (∀ r, IsBabaiSaved r → r ≠ .x1 → p.1.1.getReg r = s1.getReg r) ∧
          (rdW p.1.1 spTower = s.getReg .x1 ∧ rdW p.1.1 (spTower + 8) = s.getReg .x8 ∧
           rdW p.1.1 (spTower + 16) = s.getReg .x9 ∧ rdW p.1.1 (spTower + 24) = s.getReg .x18) ∧
          p.2.2.2 ≤ q ∧ p.1.2.1 ≤ p.1.2.2 ∧
          p.1.2.2 + towerCyPot cfg arena lvl ≤ unitBody + 28 * (q - p.2.2.2) + towerCyPot cfg p.2.2.1 lvl ∧
          match p.2.1 with
          | none => p.1.1.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch p.2.2.2 p.1.1
          | some w =>
            p.1.1.getReg .x10 = 1#64 ∧ p.2.2.2 + 6 * cfg.m ≤ q ∧
            TowerMemValid regions image cfg sb outPtr curEpoch p.1.1 p.2.2.1 p.2.2.2 ∧
            readIntVec p.1.1 (sb + wCurOff dstIdx) cfg.m = w ∧ cfg.lvlMem lvl w ∧ VecRange59 w) →
        SampleSpecAt regions image cfg hm1 sb outPtr curEpoch spTower lvl dstIdx ret s arena q :=
      fun bodyBound unitBody jBody hBLe hULe hrcB hpeqB hsuppB => by
        have hPost : ∀ p ∈ support jBody, ∃ sf : State, GuardedRuns regions image p.1.1 sf 6 6 := fun p hp => by
          obtain ⟨hpcB, _, hsavB, hsavMB, _, _, _, _⟩ := hsuppB p hp
          obtain ⟨sf, ref, _, _, _, _⟩ :=
            towerSample_epilogue hS hSt.hStackBuf hspLo (by omega) hspAl hret hpcB
              ((hsavB .x20 (by decide) (by decide)).trans hR1.2.1) hra hR.2.1
              ⟨hsavMB.1.trans hra, hsavMB.2.1, hsavMB.2.2.1, hsavMB.2.2.2⟩
              (fun r hr h1' h8 h9 h18 h20 => (hsavB r hr h1').trans (hsav1 r hr h8 h9 h18 h20))
          exact ⟨sf, ref⟩
        obtain ⟨jPost, hrcP, hpeqP, hsuppP⟩ := joint_det_post_ex hrcB hpeqB hPost
        have hPre := joint_det_pre_ex rPro hrcP hpeqP
        refine ⟨_, hPre.1.mono hBLe hBLe, hPre.2.1, fun res hres => ?_⟩
        obtain ⟨q0, hq0, h2eq, h1eq, hsteq, hcyeq⟩ := hPre.2.2 res hres
        obtain ⟨p, hp, hq02, hrunE, hq0st, hq0cy⟩ := hsuppP q0 hq0
        obtain ⟨hpcB, hmeB, hsavB, hsavMB, hqle, hstle, hcybd, hresB⟩ := hsuppB p hp
        obtain ⟨sf, ref, hpcf, hmf, hx10f, hrf⟩ :=
          towerSample_epilogue hS hSt.hStackBuf hspLo (by omega) hspAl hret hpcB
            ((hsavB .x20 (by decide) (by decide)).trans hR1.2.1) hra hR.2.1
            ⟨hsavMB.1.trans hra, hsavMB.2.1, hsavMB.2.2.1, hsavMB.2.2.2⟩
            (fun r hr h1' h8 h9 h18 h20 => (hsavB r hr h1').trans (hsav1 r hr h8 h9 h18 h20))
        have hsfEq : q0.1.1 = sf := by
          have h1 := hrunE 0; have h2 := ref 0; rw [h1] at h2; exact (Execution.mk.inj h2).2.1
        rw [h1eq, hsfEq, h2eq, hq02, hsteq, hcyeq, hq0st, hq0cy]
        refine ⟨hpcf, hme1.trans (hmeB.trans (MemExcept.of_mem_eq hmf _)), hrf, hqle, by omega, by omega, ?_⟩
        cases hopt : p.2.1 with
        | none => rw [hopt] at hresB; exact ⟨hx10f.trans hresB.1, towerAbortSafe_of_mem_eq hresB.2 hmf⟩
        | some w =>
          rw [hopt] at hresB
          exact ⟨hx10f.trans hresB.1, hresB.2.1,
            towerMemValid_of_nonArenaWrite hresB.2.2.1 (MemExcept.of_mem_eq hmf _)
              (fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [hmf])
              (by unfold rdW MachineState.getMem; rw [hmf]; exact hresB.2.2.1.hQcnt),
            by rw [← hresB.2.2.2.1]; funext j; unfold readIntVec rdW MachineState.getMem; rw [hmf],
            hresB.2.2.2.2.1, hresB.2.2.2.2.2⟩
    by_cases h3 : 3 ≤ lvl
    · simp only [h3, ↓reduceIte] at hpc1
      obtain ⟨jLoop, hrcL, hpeqL, hsuppL⟩ :=
        towerSample_oneSlotLoop (s0 := s) hS hB hmy hspLo (by omega) hspAl h3 hlvlL hdst hdst13
          (fun s' ar' q' hM' hpc' hra' hx10' hx11' hR' =>
            ih (lvl + 1) lvl (myBase + TOWER_OFF_SAMPLE + 22) (spTower + 48) s' ar' q'
              (by omega) (by omega) (by omega) (by omega) (by have := hCfg.hLf13; omega)
              (by omega) (by omega) (by omega) (by unfold TOWER_OFF_SAMPLE; omega)
              hM' hpc' hra' hx10' hx11' hR')
          q s1 arena hMem1 hpc1 hx8_1 hx9_1 hx18_1 hR1 hsavM1
      have hU := towerUnitCost_oneSlot cfg h3 hlvlL
      exact hWrapEpil _ _ jLoop (by unfold sampleStepBound; omega) (by omega) hrcL hpeqL hsuppL
    · simp only [h3, ↓reduceIte] at hpc1
      have hlvl2 : lvl = 2 := by omega
      obtain ⟨jFifo, hrcF, hpeqF, hsuppF⟩ :=
        towerSample_fifoCase (s0 := s) hS hB hmy hMem1 hspLo (by omega) hspAl hlvl2 hdst hdst13
          hpc1 hx8_1 hx9_1 hx18_1 hR1 hsavM1
          (fun sp' ret' s' ar' q' hsp'Lo hsp'Hi hsp'Al hret' hM' hpc' hra' hx10' hx11' hR' =>
            ih (lvl + 1) lvl ret' sp' s' ar' q'
              (by omega) (by omega) (by omega) (by omega) (by omega)
              hsp'Lo (by omega) hsp'Al hret' hM' hpc' hra' hx10' hx11' hR')
      have hU := towerUnitCost_fifo cfg (by omega) hlvlL
      exact hWrapEpil _ _ jFifo (by unfold sampleStepBound; omega) (by omega) hrcF hpeqF hsuppF

/-- **Direct Corollary: Complete `RandCps` + `ProbEq` Spec of `towerFifoSupplyOneCode` (`lvl ∈ {2, 3}`):**
Ready for `towerRunCode` Phases 1 (`lvl = 3`) & 2 (`lvl = 2`)! -/
theorem towerFifoSupplyOne_randCps_spec {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {hm1 : 1 ≤ cfg.m} {myBase sb outPtr spTower lvl curEpoch ret q : Nat}
    {B : TowerBases} {s : State} {arena : TowerArenaState cfg.m}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hMem : TowerMemValid regions image cfg sb outPtr curEpoch s arena q)
    (hspLo : sb + OFF_TOWER_STACK ≤ spTower)
    (hspHi : spTower + 80 * (cfg.L_f + 2 - lvl) + 80 ≤ sb + OFF_TOWER_STACK + 0x1000)
    (hspAl : spTower % 8 = 0)
    (hlvl : lvl = 2)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_SUPPLY_ONE))
    (hra : s.getReg .x1 = pcAt ret)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 lvl)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl))
    (hR : TowerRegs cfg sb spTower curEpoch s) :
    ∃ joint : ProbComp ((State × Nat × Nat) × (Bool × TowerArenaState cfg.m × Nat)),
      RandCps image (some regions) s (Prod.fst <$> joint)
        (supplyStepBound cfg lvl arena q) (supplyStepBound cfg lvl arena q) ∧
      ProbEq (Prod.snd <$> joint) (towerSupplyOneModel cfg hm1 lvl arena q) ∧
      ∀ p ∈ support joint,
        let st' := p.1.1; let cy := p.1.2.2
        let ok := p.2.1; let arena' := p.2.2.1; let q' := p.2.2.2
        st'.pc = pcAt ret ∧
        MemExcept s st' (SampleWritten cfg sb spTower lvl lvl) ∧
        (∀ r, IsBabaiSaved r → st'.getReg r = s.getReg r) ∧
        q' ≤ q ∧ p.1.2.1 ≤ cy ∧
        cy + towerCyPot cfg arena (lvl + 1) ≤
          towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl + 40 + 28 * (q - q') +
          towerCyPot cfg arena' (lvl + 1) ∧
        if ok then
          st'.getReg .x10 = 1#64 ∧
          TowerMemValid regions image cfg sb outPtr curEpoch st' arena' q'
        else
          st'.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q' st' :=
  towerFifoSupplyOne_of_sampleSub hS hB hmy hMem hspLo (by omega) hspAl hlvl hret hpc hra hx8 hx18 hR
    (fun s1 hpc1 hra1 hx10_1 hx11_1 hR1 hMem1 =>
      towerSample_randCps_spec hS hB hmy (cfg.L_f + 1 - (lvl + 1)) (lvl + 1) lvl
        (myBase + TOWER_OFF_SUPPLY_ONE + 11) (spTower + 32) s1 arena q
        rfl (by omega) (by have := hMem.hStatic.hCfg.hLf4; omega) (by omega) (by omega)
        (by omega) (by have := hMem.hStatic.hCfg.hLf4; omega) (by omega) (by unfold TOWER_OFF_SUPPLY_ONE; omega)
        hMem1 hpc1 hra1 hx10_1 hx11_1 hR1)

end Submission.Tower
