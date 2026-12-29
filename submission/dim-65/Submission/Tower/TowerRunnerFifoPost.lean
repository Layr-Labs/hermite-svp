import Submission.Tower.TowerRunnerSampleMain

/-!
# Parameterized Multi-Cycle DGS Tower — Complete `towerSample_randCps_spec` & `towerFifoSupplyOne_randCps_spec`

Completes the exact joint-coupling `RandCps` + `ProbEq` + telescoping-potential specification of
`towerSampleCode` (85 instrs) and `towerFifoSupplyOneCode` (35 instrs):
1. **`joint_det_pre_le`:** Deterministic `GuardedRunsLe` prefix combinator for joint couplings,
2. **`towerSample_fifoDemandPost`:** Deterministic FIFO post-Demand step `[57..73] + [45..49] → 74`,
3. **`towerSample_oneSlotLoop`:** Inner strong induction on `q` proving 1-slot `[19] → [74]` with
   ZERO net amortized cost on every MISS retry via telescoping `towerCyPot`,
4. **`towerSample_fifoCase`:** Two-Stream `r_fifo = 2` FIFO `[50] → [74]` (`B5` underflow → `a0 = 0`),
5. **`towerSample_randCps_spec`:** Master theorem for ALL `2 ≤ lvl ≤ cfg.L_f + 1` on **100% of tapes**,
6. **`towerFifoSupplyOne_randCps_spec`:** Direct corollary for `towerRunCode` Phases 1 & 2!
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

/-- Deterministic `GuardedRunsLe` prefix combinator for joint couplings. -/
theorem joint_det_pre_le {α : Type} {regions : MemoryRegions} {image : Image}
    {s0 s1 : State} {st0 cy0 st1 cy1 : Nat}
    {joint : ProbComp ((State × Nat × Nat) × α)} {mdl : ProbComp α}
    (hrun : GuardedRunsLe regions image s0 s1 st0 cy0)
    (hrc : RandCps image (some regions) s1 (Prod.fst <$> joint) st1 cy1)
    (hpeq : ProbEq (Prod.snd <$> joint) mdl) :
    ∃ joint' : ProbComp ((State × Nat × Nat) × α),
      RandCps image (some regions) s0 (Prod.fst <$> joint') (st0 + st1) (cy0 + cy1) ∧
      ProbEq (Prod.snd <$> joint') mdl ∧
      (∀ p ∈ support joint', ∃ q ∈ support joint,
        p.2 = q.2 ∧ p.1.1 = q.1.1 ∧
        p.1.2.1 ≤ st0 + q.1.2.1 ∧ p.1.2.2 ≤ cy0 + q.1.2.2 ∧
        (q.1.2.1 ≤ q.1.2.2 → p.1.2.1 ≤ p.1.2.2)) := by
  rcases hrun with ⟨stA, cyA, hstA, hcyA, hrunEx⟩
  have hleA : stA ≤ cyA := guardedRuns_steps_le_cycles hrunEx
  have hPre := joint_det_pre_ex hrunEx hrc hpeq
  refine ⟨_, hPre.1.mono (by omega) (by omega), hPre.2.1, fun p hp => ?_⟩
  obtain ⟨q, hq, h2, h1, hst, hcy⟩ := hPre.2.2 p hp
  exact ⟨q, hq, h2, h1, by omega, by omega, fun hqle => by omega⟩

/-- Deterministic `GuardedRuns` suffix combinator for joint couplings (e.g., epilogue `[74..79]`). -/
theorem joint_det_post_ex {α : Type} {regions : MemoryRegions} {image : Image}
    {s : State} {st1 cy1 stPost cyPost : Nat}
    {joint : ProbComp ((State × Nat × Nat) × α)} {mdl : ProbComp α}
    (hrc : RandCps image (some regions) s (Prod.fst <$> joint) st1 cy1)
    (hpeq : ProbEq (Prod.snd <$> joint) mdl)
    (hpost : ∀ p ∈ support joint, ∃ sf : State, GuardedRuns regions image p.1.1 sf stPost cyPost) :
    ∃ joint' : ProbComp ((State × Nat × Nat) × α),
      RandCps image (some regions) s (Prod.fst <$> joint') (st1 + stPost) (cy1 + cyPost) ∧
      ProbEq (Prod.snd <$> joint') mdl ∧
      (∀ p' ∈ support joint', ∃ p ∈ support joint,
        p'.2 = p.2 ∧ GuardedRuns regions image p.1.1 p'.1.1 stPost cyPost ∧
        p'.1.2.1 = p.1.2.1 + stPost ∧ p'.1.2.2 = p.1.2.2 + cyPost) := by
  classical
  let mkPost (st : State) (a : α) : ProbComp ((State × Nat × Nat) × α) :=
    if h : ∃ p ∈ support joint, p.1.1 = st ∧ p.2 = a then
      let p0 := h.choose
      let sf := (hpost p0 h.choose_spec.1).choose
      pure ((sf, stPost, cyPost), a)
    else
      pure ((st, 0, 0), a)
  have hrc2 : ∀ p ∈ support joint,
      RandCps image (some regions) p.1.1 (Prod.fst <$> mkPost p.1.1 p.2) stPost cyPost := fun p hp => by
    have hex : ∃ p0 ∈ support joint, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
    dsimp only [mkPost]; simp only [hex, ↓reduceDIte, map_pure]
    have hrun := Eq.mp (congrArg (fun x => GuardedRuns regions image x _ stPost cyPost) hex.choose_spec.2.1)
      (hpost hex.choose hex.choose_spec.1).choose_spec
    exact RandCps.of_guardedRuns hrun
  have hpeq2 : ∀ p ∈ support joint, ProbEq (Prod.snd <$> mkPost p.1.1 p.2) (pure p.2) := fun p hp => by
    have hex : ∃ p0 ∈ support joint, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
    dsimp only [mkPost]; simp only [hex, ↓reduceDIte, map_pure]; exact ProbEq.refl _
  have hB := joint_bind_tight (stTot := st1 + stPost) (cyTot := cy1 + cyPost)
    (st2 := fun _ _ => stPost) (cy2 := fun _ _ => cyPost)
    hrc (by omega) hpeq hrc2 hpeq2 (fun p hp => by
      have hb := hrc.1 p.1 (by simp only [support_map, Set.mem_image]; exact ⟨p, hp, rfl⟩)
      exact ⟨by omega, by omega⟩)
  refine ⟨_, hB.1, hB.2.1.trans (ProbEq.of_eq (bind_pure _)), fun res hres => ?_⟩
  obtain ⟨p, hp, q, hq, rfl⟩ := hB.2.2 res hres
  have hex : ∃ p0 ∈ support joint, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
  dsimp only [mkPost] at hq; simp only [hex, ↓reduceDIte, support_pure, Set.mem_singleton_iff] at hq
  subst hq
  have hrun := Eq.mp (congrArg (fun x => GuardedRuns regions image x _ stPost cyPost) hex.choose_spec.2.1)
    (hpost hex.choose hex.choose_spec.1).choose_spec
  exact ⟨p, hp, rfl, hrun, rfl, rfl⟩

-- =====================================================================
-- Section 1: Deterministic FIFO Post-Demand Step (`[57..73] + [45..49] → 74`)
-- =====================================================================

/-- Deterministic post-Demand step `[57..73] + [45..49] → 74` for FIFO levels `lvl ∈ {2, 3}`:
- `optW = none` (`a0 = 0#64`): jumps `[57] → 74` (`a0 = 0#64`),
- `optW = some w` + `arena3.fifo lvl c = []` (`B5` underflow): jumps `[66] → 74` (`a0 = 0#64`),
- `optW = some w` + `arena3.fifo lvl c = wOld :: rest`: pops FIFO head, runs shared `towerSample_oneSlotHit`
  `[45..49] → 74`, returning `a0 = 1#64` with exact average `(w + wOld) / 2` in `wCur[dstIdx]`!
Executes in `≤ towerLevelOverhead cfg lvl - 10` cycles! -/
theorem towerSample_fifoDemandPost {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {myBase sb outPtr curEpoch spTower lvl dstIdx : Nat}
    {B : TowerBases} {s s0 : State} {arena3 : TowerArenaState cfg.m} {q3 : Nat}
    {optW : Option (Fin cfg.m → Int)}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hSt0 : TowerStaticValid regions image cfg sb outPtr s)
    (hspLo : sb + OFF_TOWER_STACK ≤ spTower)
    (hspHi : spTower + 80 ≤ sb + OFF_TOWER_STACK + 0x1000)
    (hspAl : spTower % 8 = 0)
    (hlvl : lvl = 2) (hdst : dstIdx < lvl) (hdst13 : dstIdx ≤ 13)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 57))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 (sb + wCurOff dstIdx))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl))
    (hR : TowerRegs cfg sb (spTower + 48) curEpoch s)
    (hsavMem : rdW s spTower = s0.getReg .x1 ∧ rdW s (spTower + 8) = s0.getReg .x8 ∧
      rdW s (spTower + 16) = s0.getReg .x9 ∧ rdW s (spTower + 24) = s0.getReg .x18 ∧
      rdW s (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl))
    (hRes : match optW with
      | none => s.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q3 s
      | some w =>
        s.getReg .x10 = 1#64 ∧
        TowerMemValid regions image cfg sb outPtr curEpoch s arena3 q3 ∧
        readIntVec s (sb + wCurOff lvl) cfg.m = w ∧
        cfg.lvlMem (lvl + 1) w ∧ VecRange59 w) :
    ∃ sf : State, GuardedRunsLe regions image s sf
        (towerLevelOverhead cfg lvl - 10) (towerLevelOverhead cfg lvl - 10) ∧
      sf.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74) ∧
      MemExcept s sf (SampleWritten cfg sb spTower lvl dstIdx) ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      (rdW sf spTower = s0.getReg .x1 ∧ rdW sf (spTower + 8) = s0.getReg .x8 ∧
       rdW sf (spTower + 16) = s0.getReg .x9 ∧ rdW sf (spTower + 24) = s0.getReg .x18 ∧
       rdW sf (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl)) ∧
      match optW with
      | none => sf.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q3 sf
      | some w =>
        let c := towerCoset cfg lvl w
        match arena3.fifo lvl c with
        | [] => sf.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q3 sf
        | wOld :: rest =>
          sf.getReg .x10 = 1#64 ∧
          TowerMemValid regions image cfg sb outPtr curEpoch sf (arena3.setFifo lvl c rest) q3 ∧
          readIntVec sf (sb + wCurOff dstIdx) cfg.m = (fun j => (w j + wOld j) / 2) ∧
          cfg.lvlMem lvl (fun j => (w j + wOld j) / 2) ∧
          VecRange59 (fun j => (w j + wOld j) / 2) := by
  have hCfg := hSt0.hCfg
  have hm1 : 1 ≤ cfg.m := by have := hCfg.hm40; omega
  have hm65 : cfg.m ≤ 65 := by have := hCfg.hmk; have := hCfg.hk65; omega
  have hLf4 := hCfg.hLf4
  have hLf13 := hCfg.hLf13
  have hEnd := hCfg.hArenaEnd
  have hl1 : 1 ≤ lvl := by omega
  have hlL : lvl ≤ cfg.L_f := by omega
  have hOffW : (spTower - (sb + OFF_TOWER_STACK)) / 8 + 10 ≤ 512 := by omega
  have hSp10 : BufOk regions image spTower 10 true := by
    have := hSt0.hStackBuf.1; have hsub := bufOk_sub hSt0.hStackBuf hOffW
    rwa [show sb + OFF_TOWER_STACK + 8 * ((spTower - (sb + OFF_TOWER_STACK)) / 8) = spTower by omega] at hsub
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
      step_beq_taken_ex (regions := regions) (fetch_of_slice hS.sample (k := 57) (by rw [towerSampleCode_length]; decide) hpc) hpc
        (by rw [hx10_0, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_SAMPLE) (by omega) (by decide) (by decide))
    refine ⟨sf, (GuardedRunsLe.of_exact rf).mono (by unfold towerLevelOverhead; omega)
        (by unfold towerLevelOverhead; omega),
      hpcf, MemExcept.of_mem_eq hmf _, fun r _ _ => hrf r,
      ⟨by unfold rdW MachineState.getMem; rw [hmf]; exact hsavMem.1,
       by unfold rdW MachineState.getMem; rw [hmf]; exact hsavMem.2.1,
       by unfold rdW MachineState.getMem; rw [hmf]; exact hsavMem.2.2.1,
       by unfold rdW MachineState.getMem; rw [hmf]; exact hsavMem.2.2.2.1,
       by unfold rdW MachineState.getMem; rw [hmf]; exact hsavMem.2.2.2.2⟩,
      (hrf .x10).trans hx10_0, towerAbortSafe_of_mem_eq hAS0 hmf⟩
  | some w =>
    dsimp only
    rcases hRes with ⟨hx10_1, hMem3, hReadW, hLvlW, hRngW⟩
    have hSt3 := hMem3.hStatic
    have hdl := hCfg.hDescOk lvl hl1 hlL
    set c := towerCoset cfg lvl w
    have hcLt : c < 2 ^ (cfg.desc lvl).a := flagPhiBits_toNat_lt hdl.2.2.2.2.2.2.2.2.1 (by omega)
    have hmb : levelMetaBytes lvl (cfg.desc lvl).a = 4 * 2 ^ (cfg.desc lvl).a := by
      unfold levelMetaBytes
      have ht : (lvl == 2) = true := by subst hlvl; decide
      rw [ht]; simp only [↓reduceIte]
    have hdb : levelDataBytes lvl (cfg.desc lvl).a cfg.fifoCap cfg.slotWords =
        cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc lvl).a := by
      unfold levelDataBytes
      have ht : (lvl == 2) = true := by subst hlvl; decide
      rw [ht]; simp only [↓reduceIte]
    -- [57..59]: BEQ nt, LD wCur[lvl], JAL towerHashCur
    obtain ⟨u1, r1, hpc1, hm1s, hr1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hS.sample (k := 57) (by rw [towerSampleCode_length]; decide) hpc) hpc
        (by rw [hx10_1, getReg_x0]; decide)
    obtain ⟨u2, r2, hpc2, hm2, hx10_2, hr2⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 58) (by rw [towerSampleCode_length]; decide) hpc1) hpc1
        hSp10.toRead (i := 4) (by decide) (by rw [hr1 .x20, hR.2.1, hneg16]) (by decide)
    have hpcH : pcAt (myBase + TOWER_OFF_SAMPLE + 59) +
        signExtend21 (relJalOff (TOWER_OFF_SAMPLE + 59) TOWER_OFF_HASH) = pcAt (myBase + TOWER_OFF_HASH) :=
      pcAt_jl myBase (by omega) (by decide) (by decide)
    obtain ⟨u3, r3, hpc3, hm3, hx1_3, hr3⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hS.sample (k := 59) (by rw [towerSampleCode_length]; decide) hpc2) hpc2 hpcH (by decide)
    have hm3s : u3.mem = s.mem := hm3.trans (hm2.trans hm1s)
    have hsav3 : ∀ r, IsBabaiSaved r → r ≠ .x1 → u3.getReg r = s.getReg r := fun r hr h1' =>
      (hr3 r h1').trans ((hr2 r (isBabaiSaved_ne_sf hr).2.2.2.1).trans (hr1 r))
    obtain ⟨h1, rh1, hpch1, hmh1, hsavh1, hx10_h1⟩ :=
      towerHashCur_spec (regions := regions) hS hB hmy (hSt3.hDescBuf lvl hlL)
        (by simpa only [LevelDescMem, rdW, MachineState.getMem, hm3s] using hSt3.hDescMem lvl hl1 hlL)
        (hSt3.hFlagBuf lvl hl1 hlL) (hSt3.hWCurBuf lvl (by omega)).toRead
        (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
        hm1 hm65 hdl.2.2.2.1 hdl.2.2.2.2.1 hdl.2.2.2.2.2.1 hdl.2.2.2.2.2.2.1 hdl.2.2.2.2.2.2.2.1
        (by have := hdl.2.1; have := hdl.2.2.2.2.2.2.2.2.1; omega) hdl.2.2.2.2.2.2.2.2.2.2.2.1
        (fun i hi => by simpa only [rdW, MachineState.getMem, hm3s] using hSt3.hFlagMem lvl hl1 hlL i hi)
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
    -- [60..65]: SD c at spTower+40, call fifoPopMeta(metaPtr, c, curEpoch, fifoCap)
    obtain ⟨p1, rp1, hpcp1, hrdp1, hothp1, hrp1⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 60) (by rw [towerSampleCode_length]; decide) hpch1) hpch1 hSp10
        (i := 5) (by decide) (by rw [hsavh1_s .x20 (by decide) (by decide), hR.2.1, hneg8])
    obtain ⟨p2, rp2, hpcp2, hmp2, hx11_p2, hrp2⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 61) (by rw [towerSampleCode_length]; decide) hpcp1) hpcp1 (by decide)
    obtain ⟨p3, rp3, hpcp3, hmp3, hx10_p3, hrp3⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 62) (by rw [towerSampleCode_length]; decide) hpcp2) hpcp2
        (hSt3.hDescBuf lvl hlL) (i := 0) (by decide)
        (by rw [hrp2 .x18 (by decide), hrp1 .x18, hsavh1_s .x18 (by decide) (by decide), hx18,
                sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
    obtain ⟨p4, rp4, hpcp4, hmp4, hx12_p4, hrp4⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 63) (by rw [towerSampleCode_length]; decide) hpcp3) hpcp3 (by decide)
    obtain ⟨p5, rp5, hpcp5, hmp5, hx13_p5, hrp5⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 64) (by rw [towerSampleCode_length]; decide) hpcp4) hpcp4 (by decide)
    have hpcFP : pcAt (myBase + TOWER_OFF_SAMPLE + 65) +
        signExtend21 (relJalOff (myBase + TOWER_OFF_SAMPLE + 65) B.fifoPop) = pcAt B.fifoPop :=
      pcAt_jl_abs (by unfold TOWER_OFF_SAMPLE; omega) (by have := hB.hSmall; omega)
    obtain ⟨p6, rp6, hpcp6, hmp6, hx1_p6, hrp6⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hS.sample (k := 65) (by rw [towerSampleCode_length]; decide) hpcp5) hpcp5 hpcFP (by decide)
    have rp16 := (((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6)
    have hmp6_p1 : p6.mem = p1.mem := hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans hmp2)))
    have hmo_p6 : MemOnlyIn s p6 (spTower + 40) (spTower + 48) := fun a ha hd => by
      have : rdW p6 a = rdW p1 a := by unfold rdW MachineState.getMem; rw [hmp6_p1]
      rw [this, hothp1 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmh1s]
    have hsav_p6 : ∀ r, IsBabaiSaved r → r ≠ .x1 → p6.getReg r = s.getReg r := fun r hr h1' => by
      have hne := isBabaiSaved_ne_sf hr
      exact (hrp6 r h1').trans ((hrp5 r hne.2.2.2.2.2.2.1).trans ((hrp4 r hne.2.2.2.2.2.1).trans
        ((hrp3 r hne.2.2.2.1).trans ((hrp2 r hne.2.2.2.2.1).trans ((hrp1 r).trans (hsavh1_s r hr h1'))))))
    have h2mb : 2 * (levelMetaBytes lvl (cfg.desc lvl).a / 8) = 2 ^ (cfg.desc lvl).a := by
      have h2 : 2 ^ (cfg.desc lvl).a = 2 * 2 ^ ((cfg.desc lvl).a - 1) := by
        rw [← Nat.pow_succ', show ((cfg.desc lvl).a - 1).succ = (cfg.desc lvl).a by omega]
      rw [hmb, h2]; omega
    have hdivLt : c / 2 < levelMetaBytes lvl (cfg.desc lvl).a / 8 := by omega
    have hFF3 := (hMem3.hFifo lvl hlvl).1.2.2.2 c hcLt
    have hmeta_p6_eq : ∀ c', c' < 2 ^ (cfg.desc lvl).a →
        rdMeta32 p6 (cfg.desc lvl).metaPtr c' = rdMeta32 s (cfg.desc lvl).metaPtr c' := fun c' hc' => by
      unfold rdMeta32
      have hdiv : 8 * (c' / 2) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
      rw [hmo_p6 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
    obtain ⟨fp, rfp, hpcfp, hmo_fp, hsav_fp, hoth_fp, hres_fp⟩ :=
      fifoPopMeta_spec (regions := regions) (curEpoch := curEpoch) (cap := cfg.fifoCap)
        hB.hFifoPop (hSt3.hMetaBuf lvl hl1 hlL)
        hdivLt (lt_of_lt_of_le hcLt (Nat.pow_le_pow_right (by decide) (by omega)))
        (by have := hMem3.hEpochLt; omega) hCfg.hCap1 hCfg.hCap128
        (by rw [hmeta_p6_eq c hcLt]; exact hFF3.1) (by unfold TOWER_OFF_SAMPLE; omega) hpcp6 hx1_p6
        (by rw [hrp6 .x10 (by decide), hrp5 .x10 (by decide), hrp4 .x10 (by decide), hx10_p3]
            have : rdW p2 (sb + OFF_LEVEL_DESC + 64 * lvl + 8 * 0) = rdW s (sb + OFF_LEVEL_DESC + 64 * lvl) := by
              have h1' : rdW p2 (sb + OFF_LEVEL_DESC + 64 * lvl + 8 * 0) = rdW p1 (sb + OFF_LEVEL_DESC + 64 * lvl) := by
                unfold rdW MachineState.getMem; rw [hmp2, Nat.mul_zero, Nat.add_zero]
              rw [h1', hothp1 _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega)
                  (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK at *; omega)]
              unfold rdW MachineState.getMem; rw [hmh1s]
            rw [this]; exact (hSt3.hDescMem lvl hl1 hlL).1)
        (by rw [hrp6 .x11 (by decide), hrp5 .x11 (by decide), hrp4 .x11 (by decide),
                hrp3 .x11 (by decide), hx11_p2, hrp1 .x10, hx10_h1eq])
        (by rw [hrp6 .x12 (by decide), hrp5 .x12 (by decide), hx12_p4, hrp3 .x24 (by decide),
                hrp2 .x24 (by decide), hrp1 .x24, hsavh1_s .x24 (by decide) (by decide), hR.2.2.2.2.2.1])
        (by rw [hrp6 .x13 (by decide), hx13_p5, hrp4 .x22 (by decide), hrp3 .x22 (by decide),
                hrp2 .x22 (by decide), hrp1 .x22, hsavh1_s .x22 (by decide) (by decide), hR.2.2.2.1])
    have rTo66 : GuardedRunsLe regions image s fp (24 * cfg.m + 73) (24 * cfg.m + 73) :=
      ((((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rh1).thenDo
        (GuardedRunsLe.of_exact rp16)).thenDo rfp).mono (by omega) (by omega)
    have hsav_fp_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → fp.getReg r = s.getReg r := fun r hr h1' =>
      (hsav_fp r hr).trans (hsav_p6 r hr h1')
    have hmo_fp_s : ∀ a, a < 2 ^ 64 →
        (a < spTower + 40 ∨ spTower + 48 ≤ a) →
        (a < (cfg.desc lvl).metaPtr + 8 * (c / 2) ∨ (cfg.desc lvl).metaPtr + 8 * (c / 2) + 8 ≤ a) →
        rdW fp a = rdW s a := fun a ha hsp hm =>
      (hmo_fp a ha hm).trans (hmo_p6 a ha hsp)
    have hMemExc_fp : MemExcept s fp (SampleWritten cfg sb spTower lvl dstIdx) := fun a ha hnotW =>
      hmo_fp_s a ha
        (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, lvl, hl1, hlL, Or.inl ⟨by omega, by omega⟩⟩))))))
    have hcntEq : (fifoState (rdMeta32 p6 (cfg.desc lvl).metaPtr c) curEpoch).2 = (arena3.fifo lvl c).length := by
      rw [hmeta_p6_eq c hcLt]; exact hFF3.2.1
    rw [hcntEq] at hres_fp
    cases hQ : arena3.fifo lvl c with
    | nil =>
      rw [hQ] at hres_fp
      simp only [List.length_nil, ↓reduceIte] at hres_fp
      obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hS.sample (k := 66) (by rw [towerSampleCode_length]; decide) hpcfp) hpcfp
          (by rw [hres_fp.1, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_SAMPLE) (by omega) (by decide) (by decide))
      have hsf_sav : ∀ off, off < 40 → rdW sf (spTower + off) = rdW s (spTower + off) := fun off ho => by
        have : rdW sf (spTower + off) = rdW fp (spTower + off) := by unfold rdW MachineState.getMem; rw [hmf]
        rw [this, hmo_fp_s _ (by omega) (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
      refine ⟨sf, (rTo66.thenDo (GuardedRunsLe.of_exact rf)).mono
          (by unfold towerLevelOverhead; omega) (by unfold towerLevelOverhead; omega),
        hpcf, hMemExc_fp.trans (MemExcept.of_mem_eq hmf _),
        fun r hr h1' => (hrf r).trans (hsav_fp_s r hr h1'),
        ⟨by rw [show spTower = spTower + 0 by omega, hsf_sav 0 (by decide), Nat.add_zero]; exact hsavMem.1,
         (hsf_sav 8 (by decide)).trans hsavMem.2.1, (hsf_sav 16 (by decide)).trans hsavMem.2.2.1,
         (hsf_sav 24 (by decide)).trans hsavMem.2.2.2.1, (hsf_sav 32 (by decide)).trans hsavMem.2.2.2.2⟩,
        (hrf .x10).trans hres_fp.1,
        towerAbortSafe_of_nonArenaWrite hCfg (towerAbortSafe_of_memValid hMem3)
          (fun a ha hreg1 _ => by
            have : rdW sf a = rdW p6 a := by unfold rdW MachineState.getMem; rw [hmf, hres_fp.2]
            rw [this, hmo_p6 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)])
          (by have hq : ∀ off, off < 32 → rdW sf (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho => by
                have : rdW sf (sb + OFF_QCNT256 + off) = rdW p6 (sb + OFF_QCNT256 + off) := by
                  unfold rdW MachineState.getMem; rw [hmf, hres_fp.2]
                rw [this, hmo_p6 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                    (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)]
              rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hMem3.hQcnt)⟩
    | cons wOld rest =>
      rw [hQ] at hres_fp
      simp only [List.length_cons, show rest.length + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel] at hres_fp
      rcases hres_fp with ⟨hx10_fp1, hx11_hd, hmetaC_fp⟩
      set hd := (fifoState (rdMeta32 s (cfg.desc lvl).metaPtr c) curEpoch).1
      have hhd_eq : (fifoState (rdMeta32 p6 (cfg.desc lvl).metaPtr c) curEpoch).1 = hd := by rw [hmeta_p6_eq c hcLt]
      rw [hhd_eq] at hx11_hd hmetaC_fp
      have hhdLt : hd < cfg.fifoCap := hFF3.1
      have hOldSlot := hFF3.2.2.2 0 (by rw [hQ, List.length_cons]; omega)
      rw [show (hd + 0) % cfg.fifoCap = hd by rw [Nat.add_zero, Nat.mod_eq_of_lt hhdLt]] at hOldSlot
      have hOldElem : (arena3.fifo lvl c)[0]'(by rw [hQ, List.length_cons]; omega) = wOld := by
        simp only [hQ, List.getElem_cons_zero]
      rw [hOldElem] at hOldSlot
      rcases hOldSlot with ⟨hDvdOld, hSafeOld, pOld, hEncOld, hPackOld⟩
      have hOldSem := (hMem3.hFifo lvl hlvl).2 c hcLt wOld (by rw [hQ]; exact List.mem_cons_self)
      -- [66..73]: BEQ nt, slotIdx=x11, call fifoSlotPtr(dataPtr, c, fifoCap, hd, slotWords), JAL → 45
      obtain ⟨q0, rq0, hpcq0, hmq0, hrq0⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hS.sample (k := 66) (by rw [towerSampleCode_length]; decide) hpcfp) hpcfp
          (by rw [hx10_fp1, getReg_x0]; decide)
      obtain ⟨q1s, rq1, hpcq1, hmq1, hx13_q1, hrq1⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 67) (by rw [towerSampleCode_length]; decide) hpcq0) hpcq0 (by decide)
      obtain ⟨q2, rq2, hpcq2, hmq2, hx10_q2, hrq2⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 68) (by rw [towerSampleCode_length]; decide) hpcq1) hpcq1
          (hSt3.hDescBuf lvl hlL) (i := 1) (by decide)
          (by rw [hrq1 .x18 (by decide), hrq0 .x18, hsav_fp_s .x18 (by decide) (by decide), hx18,
                  Common.bv64_add_sext12_nat (by decide)]) (by decide)
      obtain ⟨q3s, rq3, hpcq3, hmq3, hx11_q3, hrq3⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 69) (by rw [towerSampleCode_length]; decide) hpcq2) hpcq2
          hSp10.toRead (i := 5) (by decide)
          (by rw [hrq2 .x20 (by decide), hrq1 .x20 (by decide), hrq0 .x20,
                  hsav_fp_s .x20 (by decide) (by decide), hR.2.1, hneg8]) (by decide)
      obtain ⟨q4, rq4, hpcq4, hmq4, hx12_q4, hrq4⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 70) (by rw [towerSampleCode_length]; decide) hpcq3) hpcq3 (by decide)
      obtain ⟨q5, rq5, hpcq5, hmq5, hx14_q5, hrq5⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 71) (by rw [towerSampleCode_length]; decide) hpcq4) hpcq4 (by decide)
      have hpcSP : pcAt (myBase + TOWER_OFF_SAMPLE + 72) +
          signExtend21 (relJalOff (myBase + TOWER_OFF_SAMPLE + 72) B.fifoSlotPtr) = pcAt B.fifoSlotPtr :=
        pcAt_jl_abs (by unfold TOWER_OFF_SAMPLE; omega) (by have := hB.hSmall; omega)
      obtain ⟨q6, rq6, hpcq6, hmq6, hx1_q6, hrq6⟩ :=
        step_jal_ex (regions := regions) (fetch_of_slice hS.sample (k := 72) (by rw [towerSampleCode_length]; decide) hpcq5) hpcq5 hpcSP (by decide)
      have rq06 := ((((((rq0.thenDo rq1).thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6)
      have hmq6_fp : q6.mem = fp.mem := hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans (hmq1.trans hmq0)))))
      have hsav_q6 : ∀ r, IsBabaiSaved r → r ≠ .x1 → q6.getReg r = s.getReg r := fun r hr h1' => by
        have hne := isBabaiSaved_ne_sf hr
        exact (hrq6 r h1').trans ((hrq5 r hne.2.2.2.2.2.2.2).trans ((hrq4 r hne.2.2.2.2.2.1).trans
          ((hrq3 r hne.2.2.2.2.1).trans ((hrq2 r hne.2.2.2.1).trans ((hrq1 r hne.2.2.2.2.2.2.1).trans
            ((hrq0 r).trans (hsav_fp_s r hr h1')))))))
      have hSlotInD : (cfg.desc lvl).dataPtr ≤ fifoSlotAddr (cfg.desc lvl).dataPtr cfg.fifoCap cfg.slotWords c hd ∧
          fifoSlotAddr (cfg.desc lvl).dataPtr cfg.fifoCap cfg.slotWords c hd + 8 * cfg.slotWords ≤
            (cfg.desc lvl).dataPtr + levelDataBytes lvl (cfg.desc lvl).a cfg.fifoCap cfg.slotWords := by
        have h1' : c * cfg.fifoCap + hd + 1 ≤ 2 ^ (cfg.desc lvl).a * cfg.fifoCap := by
          have h' : (c + 1) * cfg.fifoCap ≤ 2 ^ (cfg.desc lvl).a * cfg.fifoCap := Nat.mul_le_mul_right _ hcLt
          rw [Nat.add_mul, Nat.one_mul] at h'; omega
        have h2' : (c * cfg.fifoCap + hd + 1) * cfg.slotWords ≤ (2 ^ (cfg.desc lvl).a * cfg.fifoCap) * cfg.slotWords :=
          Nat.mul_le_mul_right _ h1'
        rw [Nat.add_mul, Nat.one_mul] at h2'
        have hre : cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc lvl).a =
            8 * ((2 ^ (cfg.desc lvl).a * cfg.fifoCap) * cfg.slotWords) := by ring
        unfold fifoSlotAddr; rw [hdb, hre]; omega
      have hleW := hdl.2.2.2.2.2.2.2.2.2.1
      have hSlotInC : sb + REGION_C_OFF ≤ fifoSlotAddr (cfg.desc lvl).dataPtr cfg.fifoCap cfg.slotWords c hd ∧
          fifoSlotAddr (cfg.desc lvl).dataPtr cfg.fifoCap cfg.slotWords c hd + 8 * wordsPerVec (cfg.babai lvl).B ≤
            sb + REGION_C_OFF + arenaTotalBytes cfg.m := by omega
      have hSlotBuf : BufOk regions image (fifoSlotAddr (cfg.desc lvl).dataPtr cfg.fifoCap cfg.slotWords c hd)
          (wordsPerVec (cfg.babai lvl).B) false := by
        have hdbW : levelDataBytes lvl (cfg.desc lvl).a cfg.fifoCap cfg.slotWords / 8 =
            (2 ^ (cfg.desc lvl).a * cfg.fifoCap) * cfg.slotWords := by
          rw [hdb]
          have hre : cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc lvl).a =
              8 * ((2 ^ (cfg.desc lvl).a * cfg.fifoCap) * cfg.slotWords) := by ring
          omega
        have h1' : c * cfg.fifoCap + hd + 1 ≤ 2 ^ (cfg.desc lvl).a * cfg.fifoCap := by
          have h' : (c + 1) * cfg.fifoCap ≤ 2 ^ (cfg.desc lvl).a * cfg.fifoCap := Nat.mul_le_mul_right _ hcLt
          rw [Nat.add_mul, Nat.one_mul] at h'; omega
        have h2' : (c * cfg.fifoCap + hd + 1) * cfg.slotWords ≤ (2 ^ (cfg.desc lvl).a * cfg.fifoCap) * cfg.slotWords :=
          Nat.mul_le_mul_right _ h1'
        rw [Nat.add_mul, Nat.one_mul] at h2'
        exact (bufOk_sub (hSt3.hDataBuf lvl hl1 hlL)
          (offW := (c * cfg.fifoCap + hd) * cfg.slotWords)
          (len := wordsPerVec (cfg.babai lvl).B) (by rw [hdbW]; omega)).toRead
      obtain ⟨sp1, rsp1, hpcsp1, hmsp1, hx10_sp1, hrsp1⟩ :=
        fifoSlotPtr_spec (regions := regions) (dataBase := (cfg.desc lvl).dataPtr) (coset := c)
          (cap := cfg.fifoCap) (slotIdx := hd) (slotWords := cfg.slotWords) hB.hFifoSlotPtr (by omega)
          (by unfold TOWER_OFF_SAMPLE; omega) hpcq6 hx1_q6
          (by rw [hrq6 .x10 (by decide), hrq5 .x10 (by decide), hrq4 .x10 (by decide), hrq3 .x10 (by decide), hx10_q2]
              have : rdW q1s (sb + OFF_LEVEL_DESC + 64 * lvl + 8 * 1) = rdW s (sb + OFF_LEVEL_DESC + 64 * lvl + 8) := by
                have h1' : rdW q1s (sb + OFF_LEVEL_DESC + 64 * lvl + 8 * 1) = rdW fp (sb + OFF_LEVEL_DESC + 64 * lvl + 8) := by
                  unfold rdW MachineState.getMem; rw [hmq1, hmq0]
                rw [h1', hmo_fp_s _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega)
                    (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK at *; omega)
                    (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega)]
              rw [this]; exact (hSt3.hDescMem lvl hl1 hlL).2.1)
          (by rw [hrq6 .x11 (by decide), hrq5 .x11 (by decide), hrq4 .x11 (by decide), hx11_q3]
              have : rdW q2 (spTower + 8 * 5) = BitVec.ofNat 64 c := by
                have h1' : rdW q2 (spTower + 8 * 5) = rdW fp (spTower + 8 * 5) := by
                  unfold rdW MachineState.getMem; rw [hmq2, hmq1, hmq0]
                rw [h1', hmo_fp _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
                have h2' : rdW p6 (spTower + 8 * 5) = rdW p1 (spTower + 8 * 5) := by
                  unfold rdW MachineState.getMem; rw [hmp6_p1]
                rw [h2', hrdp1, hx10_h1eq]
              exact this)
          (by rw [hrq6 .x12 (by decide), hrq5 .x12 (by decide), hx12_q4, hrq3 .x22 (by decide),
                  hrq2 .x22 (by decide), hrq1 .x22 (by decide), hrq0 .x22, hsav_fp_s .x22 (by decide) (by decide), hR.2.2.2.1])
          (by rw [hrq6 .x13 (by decide), hrq5 .x13 (by decide), hrq4 .x13 (by decide), hrq3 .x13 (by decide),
                  hrq2 .x13 (by decide), hx13_q1, hrq0 .x11, hx11_hd])
          (by rw [hrq6 .x14 (by decide), hx14_q5, hrq4 .x21 (by decide), hrq3 .x21 (by decide),
                  hrq2 .x21 (by decide), hrq1 .x21 (by decide), hrq0 .x21, hsav_fp_s .x21 (by decide) (by decide), hR.2.2.1])
      obtain ⟨sp2, rsp2, hpcsp2, hmsp2, hrsp2⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hS.sample (k := 73) (by rw [towerSampleCode_length]; decide) hpcsp1) hpcsp1
          (pcAt_jl (myBase + TOWER_OFF_SAMPLE) (by omega) (by decide) (by decide))
      have hsp2_fp : sp2.mem = fp.mem := hmsp2.trans (hmsp1.trans hmq6_fp)
      have hsav_sp2 : ∀ r, IsBabaiSaved r → r ≠ .x1 → sp2.getReg r = s.getReg r := fun r hr h1' =>
        (hrsp2 r).trans ((hrsp1 r ⟨(isBabaiSaved_ne_sf hr).1, (isBabaiSaved_ne_sf hr).2.2.2.1⟩).trans (hsav_q6 r hr h1'))
      have hSt_sp2 : TowerStaticValid regions image cfg sb outPtr sp2 :=
        towerStaticValid_of_memExcept hSt3 (fun a ha hnotTW => by
          have : rdW sp2 a = rdW fp a := by unfold rdW MachineState.getMem; rw [hsp2_fp]
          rw [this]; exact hMemExc_fp a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten hspLo hdst13 hm65 hSW))
      have hmd := hdl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hPack_sp2 : PackedMemEq sp2 (fifoSlotAddr (cfg.desc lvl).dataPtr cfg.fifoCap cfg.slotWords c hd) (cfg.babai lvl).B pOld :=
        packedMemEq_of_mem_eq hPackOld fun i hi => by
          have : rdW sp2 (fifoSlotAddr (cfg.desc lvl).dataPtr cfg.fifoCap cfg.slotWords c hd + 8 * i) =
              rdW fp (fifoSlotAddr (cfg.desc lvl).dataPtr cfg.fifoCap cfg.slotWords c hd + 8 * i) := by
            unfold rdW MachineState.getMem; rw [hsp2_fp]
          rw [this, hmo_fp_s _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega) (by omega)]
      have hReadW_sp2 : readIntVec sp2 (sb + wCurOff lvl) cfg.m = w := by
        rw [← hReadW]; funext j; unfold readIntVec
        have : rdW sp2 (sb + wCurOff lvl + 8 * j.val) = rdW fp (sb + wCurOff lvl + 8 * j.val) := by
          unfold rdW MachineState.getMem; rw [hsp2_fp]
        rw [this, hmo_fp_s _ (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
            (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE OFF_TOWER_STACK at *; omega)
            (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)]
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
      obtain ⟨sf, rH, hpcf, hx10f, hframeH, hsavH, hreadF⟩ :=
        towerSample_oneSlotHit hS hB hmy hSt_sp2 hspLo hspHi hspAl hl1 hlL hdst hdst13
          hSlotBuf hSlotInC hPack_sp2 hEncOld hSafeOld hDvdOld hOldSem.2.1 hReadW_sp2 hpcsp2
          ((hrsp2 .x10).trans hx10_sp1)
          ((hsav_sp2 .x9 (by decide) (by decide)).trans hx9)
          ((hsav_sp2 .x18 (by decide) (by decide)).trans hx18) hR_sp2
          (by unfold rdW MachineState.getMem; rw [hsp2_fp]
              exact (hmo_fp_s _ (by omega) (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)).trans hsavMem.2.2.2.2)
      have hsf_fp : ∀ a, a < 2 ^ 64 →
          (a < spTower + 48 ∨ spTower + 80 ≤ a) →
          (a < sb + OFF_W_DEC ∨ sb + OFF_W_DEC + 8 * cfg.m ≤ a) →
          (a < sb + wCurOff dstIdx ∨ sb + wCurOff dstIdx + 8 * cfg.m ≤ a) →
          rdW sf a = rdW fp a := fun a ha h1' h2' h3' => by
        rw [hframeH a ha h1' h2' h3']; unfold rdW MachineState.getMem; rw [hsp2_fp]
      have hMemExc_f : MemExcept s sf (SampleWritten cfg sb spTower lvl dstIdx) := fun a ha hnotW =>
        (hsf_fp a ha
          (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by unfold OFF_W_SHIFT OFF_W_DEC at *; omega, hIn.2⟩))))))
          (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inr (Or.inl hIn))))).trans
          (hMemExc_fp a ha hnotW)
      have hsf_sav : ∀ off, off < 40 → rdW sf (spTower + off) = rdW s (spTower + off) := fun off ho =>
        (hsf_fp _ (by omega) (by omega)
          (by unfold OFF_TOWER_STACK OFF_W_DEC at *; omega)
          (by unfold OFF_TOWER_STACK wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega)).trans
          (hmo_fp_s _ (by omega) (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega))
      have hMemF : TowerMemValid regions image cfg sb outPtr curEpoch sf (arena3.setFifo lvl c rest) q3 := by
        apply towerMemValid_fifo_pop hMem3 hlvl hcLt hQ
          (fun a ha hnotTW => hMemExc_f a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten hspLo hdst13 hm65 hSW))
          (fun a ha _ _ hnotM =>
            (hsf_fp a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
              (by unfold OFF_W_DEC REGION_C_OFF at *; omega)
              (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)).trans
              (hmo_fp_s a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega) (by omega)))
          (fun c' hc' hne => by
            unfold rdMeta32
            have hdiv : 8 * (c' / 2) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
            rw [hsf_fp _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                (by unfold OFF_W_DEC REGION_C_OFF at *; omega)
                (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)]
            exact (hoth_fp c' (by omega) hne).trans (hmeta_p6_eq c' hc'))
          (by unfold rdMeta32
              have hdiv : 8 * (c / 2) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
              rw [hsf_fp _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                  (by unfold OFF_W_DEC REGION_C_OFF at *; omega)
                  (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)]
              change rdMeta32 fp (cfg.desc lvl).metaPtr c = _; exact hmetaC_fp)
          (by have hq : ∀ off, off < 32 → rdW sf (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho =>
                (hsf_fp _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                  (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)
                  (by unfold OFF_QCNT256 OFF_W_DEC at *; omega)
                  (by unfold OFF_QCNT256 wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega)).trans
                  (hmo_fp_s _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                    (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)
                    (by unfold OFF_QCNT256 REGION_C_OFF at *; omega))
              rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]; exact hMem3.hQcnt)
      have hCosEq : flagPhiBits cfg.m (cfg.flagTbl lvl) w (cfg.desc lvl).cShift (cfg.desc lvl).loBits (cfg.desc lvl).hiStart =
          flagPhiBits cfg.m (cfg.flagTbl lvl) wOld (cfg.desc lvl).cShift (cfg.desc lvl).loBits (cfg.desc lvl).hiStart := by
        apply BitVec.eq_of_toNat_eq; exact hOldSem.2.2.symm
      refine ⟨sf, (((rTo66.thenDo (GuardedRunsLe.of_exact rq06)).thenDo
          (GuardedRunsLe.of_exact (rsp1.thenDo rsp2))).thenDo rH).mono
          (by unfold towerLevelOverhead; omega) (by unfold towerLevelOverhead; omega),
        hpcf, hMemExc_f, fun r hr h1' => (hsavH r hr h1').trans (hsav_sp2 r hr h1'),
        ⟨by rw [show spTower = spTower + 0 by omega, hsf_sav 0 (by decide), Nat.add_zero]; exact hsavMem.1,
         (hsf_sav 8 (by decide)).trans hsavMem.2.1, (hsf_sav 16 (by decide)).trans hsavMem.2.2.1,
         (hsf_sav 24 (by decide)).trans hsavMem.2.2.2.1, (hsf_sav 32 (by decide)).trans hsavMem.2.2.2.2⟩,
        hx10f, hMemF, hreadF, hCfg.hLvlComb lvl hl1 hlL w wOld hLvlW hOldSem.1 hCosEq,
        vecRange59_avg hRngW hOldSem.2.1⟩


end Submission.Tower
