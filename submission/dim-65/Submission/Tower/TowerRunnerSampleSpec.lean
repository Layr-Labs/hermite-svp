import Submission.Tower.TowerRunnerFrame

/-! Parameterized `RandCps` + `ProbEq` + telescoping-potential specs for `towerFifoSupplyOneCode`
(35 instrs) and `towerSampleCode` prologue/epilogue (`TowerRunnerSampleSpec`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Klein Submission.Rand
open OracleComp
-- Section 1: Joint-Coupling `RandCps` Composition Combinators & Predicates

/-- Exact set of addresses `towerSampleCode(lvl, wCur[dstIdx])` may modify (strictly inside `TowerWritten`). -/
def SampleWritten (cfg : TowerConfig) (sb spTower lvl dstIdx a : Nat) : Prop :=
  InRange a (sb + KLEIN_OFF_SAVE) (sb + KLEIN_OFF_SAVE + 120) ∨
  InRange a (sb + OFF_QCNT256) (sb + OFF_QCNT256 + 32) ∨
  InRange a spTower (sb + OFF_TOWER_STACK + 0x1000) ∨
  InRange a (sb + wCurOff dstIdx) (sb + wCurOff dstIdx + 8 * cfg.m) ∨
  (∃ j, lvl ≤ j ∧ j ≤ 13 ∧ InRange a (sb + wCurOff j) (sb + wCurOff j + 8 * cfg.m)) ∨
  InRange a (sb + OFF_W_SHIFT) (sb + OFF_W_DEC + 8 * cfg.m) ∨
  ArenaWritten cfg sb a

theorem sampleWritten_sub_towerWritten {cfg : TowerConfig} {sb outPtr spTower lvl dstIdx a : Nat}
    (hsp : sb + OFF_TOWER_STACK ≤ spTower) (hdst : dstIdx ≤ 13) (hm65 : cfg.m ≤ 65)
    (h : SampleWritten cfg sb spTower lvl dstIdx a) :
    TowerWritten cfg sb outPtr a := by
  unfold SampleWritten InRange at h
  unfold TowerWritten InRange
  rcases h with h1 | h2 | h3 | h4 | ⟨j, _, hj13, h5⟩ | h6 | h7
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3.2⟩))
  · right; right; right; left
    unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE OFF_VEC_SCRATCH_END at *; omega
  · right; right; right; left
    unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE OFF_VEC_SCRATCH_END at *; omega
  · right; right; right; left
    unfold OFF_W_SHIFT OFF_W_DEC OFF_VEC_SCRATCH OFF_VEC_SCRATCH_END at *; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7))))

theorem sampleWritten_mono {cfg : TowerConfig} {sb sp1 sp2 lvl1 lvl2 dst1 dst2 a : Nat}
    (hsp : sp1 ≤ sp2) (hlvl : lvl1 ≤ lvl2)
    (hdst : dst2 = dst1 ∨ (lvl1 ≤ dst2 ∧ dst2 ≤ 13))
    (h : SampleWritten cfg sb sp2 lvl2 dst2 a) :
    SampleWritten cfg sb sp1 lvl1 dst1 a := by
  unfold SampleWritten InRange at h ⊢
  rcases h with h1 | h2 | h3 | h4 | ⟨j, hj1, hj2, h5⟩ | h6 | h7
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h3.2⟩))
  · rcases hdst with rfl | ⟨hlo, hhi⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dst2, hlo, hhi, h4⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by omega, hj2, h5⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))

theorem sampleWritten_not_stack_below {cfg : TowerConfig} {sb spTower lvl dstIdx a : Nat}
    (hm65 : cfg.m ≤ 65) (hdst : dstIdx ≤ 13)
    (hlo : sb + OFF_TOWER_STACK ≤ a) (hhi : a < spTower)
    (hspLe : spTower ≤ sb + OFF_TOWER_STACK + 0x1000) :
    ¬SampleWritten cfg sb spTower lvl dstIdx a := by
  unfold SampleWritten ArenaWritten InRange
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, _, hj13, h1, h2⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, _⟩)
  · unfold KLEIN_OFF_SAVE OFF_TOWER_STACK at *; omega
  · unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega
  · omega
  · unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE OFF_TOWER_STACK at *; omega
  · unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE OFF_TOWER_STACK at *; omega
  · unfold OFF_W_SHIFT OFF_W_DEC OFF_TOWER_STACK at *; omega
  · unfold REGION_C_OFF OFF_TOWER_STACK at *; omega

theorem sampleWritten_not_wCur {cfg : TowerConfig} {sb spTower lvl dstIdx idx a : Nat}
    (hm65 : cfg.m ≤ 65) (hdst : dstIdx ≤ 13) (hsp : sb + OFF_TOWER_STACK ≤ spTower)
    (hidx_lt : idx < lvl) (hidx_ne : idx ≠ dstIdx) (hidx13 : idx ≤ 13)
    (hlo : sb + wCurOff idx ≤ a) (hhi : a < sb + wCurOff idx + 8 * cfg.m) :
    ¬SampleWritten cfg sb spTower lvl dstIdx a := by
  unfold SampleWritten ArenaWritten InRange
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, hj1, hj13, h1, h2⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, _⟩)
  · unfold KLEIN_OFF_SAVE wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega
  · unfold OFF_QCNT256 wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega
  · unfold OFF_TOWER_STACK wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega
  · unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt <;> omega
  · unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega
  · unfold OFF_W_SHIFT OFF_W_DEC wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega
  · unfold REGION_C_OFF wCurOff OFF_VEC_SCRATCH VEC_STRIDE at *; omega

/-- Shared invariant register context for `towerFifoSupplyOneCode` and `towerSampleCode`. -/
def TowerRegs (cfg : TowerConfig) (sb spTower curEpoch : Nat) (s : State) : Prop :=
  s.getReg .x19 = BitVec.ofNat 64 (sb + OFF_W_TMP1) ∧
  s.getReg .x20 = BitVec.ofNat 64 spTower ∧
  s.getReg .x21 = BitVec.ofNat 64 cfg.slotWords ∧
  s.getReg .x22 = BitVec.ofNat 64 cfg.fifoCap ∧
  s.getReg .x23 = BitVec.ofNat 64 cfg.L_f ∧
  s.getReg .x24 = BitVec.ofNat 64 curEpoch ∧
  s.getReg .x25 = BitVec.ofNat 64 cfg.m ∧
  s.getReg .x26 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC) ∧
  s.getReg .x27 = BitVec.ofNat 64 sb

theorem towerRegs_of_babaiSaved {cfg : TowerConfig} {sb spTower curEpoch : Nat} {s s' : State}
    (hR : TowerRegs cfg sb spTower curEpoch s) (hS : ∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r) :
    TowerRegs cfg sb spTower curEpoch s' :=
  ⟨(hS .x19 (by decide)).trans hR.1, (hS .x20 (by decide)).trans hR.2.1,
   (hS .x21 (by decide)).trans hR.2.2.1, (hS .x22 (by decide)).trans hR.2.2.2.1,
   (hS .x23 (by decide)).trans hR.2.2.2.2.1, (hS .x24 (by decide)).trans hR.2.2.2.2.2.1,
   (hS .x25 (by decide)).trans hR.2.2.2.2.2.2.1, (hS .x26 (by decide)).trans hR.2.2.2.2.2.2.2.1,
   (hS .x27 (by decide)).trans hR.2.2.2.2.2.2.2.2⟩

/-- Uniform step/cycle upper bound for `towerSampleCode(lvl)` via telescoping potential. -/
noncomputable def sampleStepBound (cfg : TowerConfig) (lvl : Nat) (arena : TowerArenaState cfg.m) (q : Nat) : Nat :=
  towerUnitCost cfg lvl + 28 * q + (towerMaxPotFrom cfg lvl - towerCyPot cfg arena lvl)

/-- Uniform step/cycle upper bound for `towerFifoSupplyOneCode(lvl)` (`lvl ∈ {2, 3}`). -/
noncomputable def supplyStepBound (cfg : TowerConfig) (lvl : Nat) (arena : TowerArenaState cfg.m) (q : Nat) : Nat :=
  towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl + 40 + 28 * q +
    (towerMaxPotFrom cfg (lvl + 1) - towerCyPot cfg arena (lvl + 1))

theorem towerCyPot_le_maxPot {cfg : TowerConfig} (a : TowerArenaState cfg.m) (lvl : Nat) :
    towerCyPot cfg a lvl ≤ towerMaxPot cfg := by
  have h1 := towerCyPot_le_max cfg a lvl
  refine h1.trans ?_
  unfold towerMaxPot towerMaxPotFrom
  apply Finset.sum_le_sum_of_subset
  intro j hj
  simp only [Finset.mem_Icc] at hj ⊢
  omega

/-- Reusable deterministic prefix wrapper for a joint `(State × Nat × Nat) × α` coupling! -/
theorem joint_det_pre_ex {α : Type} {regions : MemoryRegions} {image : Image}
    {s0 s1 : State} {st0 cy0 st1 cy1 : Nat}
    {joint : ProbComp ((State × Nat × Nat) × α)} {mdl : ProbComp α}
    (hrun : GuardedRuns regions image s0 s1 st0 cy0)
    (hrc : RandCps image (some regions) s1 (Prod.fst <$> joint) st1 cy1)
    (hpeq : ProbEq (Prod.snd <$> joint) mdl) :
    let joint' := (fun p : (State × Nat × Nat) × α =>
      ((p.1.1, st0 + p.1.2.1, cy0 + p.1.2.2), p.2)) <$> joint
    RandCps image (some regions) s0 (Prod.fst <$> joint') (st0 + st1) (cy0 + cy1) ∧
    ProbEq (Prod.snd <$> joint') mdl ∧
    (∀ p ∈ support joint', ∃ q ∈ support joint,
      p.2 = q.2 ∧ p.1.1 = q.1.1 ∧ p.1.2.1 = st0 + q.1.2.1 ∧ p.1.2.2 = cy0 + q.1.2.2) := by
  have hrc0 := RandCps.of_guardedRuns hrun
  have hbind := hrc0.bind (comp2 := fun _ => Prod.fst <$> joint) (fun r hr => by
    simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hrc)
  have hEqFst : Prod.fst <$> ((fun p : (State × Nat × Nat) × α =>
      ((p.1.1, st0 + p.1.2.1, cy0 + p.1.2.2), p.2)) <$> joint) =
      (do let r1 ← (pure (s1, st0, cy0) : ProbComp (State × Nat × Nat))
          let r2 ← Prod.fst <$> joint
          pure (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2)) := by
    simp only [pure_bind, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply]
  have hEqSnd : Prod.snd <$> ((fun p : (State × Nat × Nat) × α =>
      ((p.1.1, st0 + p.1.2.1, cy0 + p.1.2.2), p.2)) <$> joint) = Prod.snd <$> joint := by
    rw [Functor.map_map]
  refine ⟨?_, ?_, ?_⟩
  · rw [hEqFst]; exact hbind
  · rw [hEqSnd]; exact hpeq
  · intro p hp
    simp only [support_map, Set.mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl, rfl, rfl, rfl⟩

/-- Tight sequential composition of two joint `(State × Nat × Nat) × α` / `β` couplings (ZERO extra assumptions!). -/
theorem joint_bind_tight {α β : Type} {regions : MemoryRegions} {image : Image}
    {s : State} {st1 cy1 stTot cyTot : Nat}
    {joint1 : ProbComp ((State × Nat × Nat) × α)} {mdl1 : ProbComp α}
    {joint2 : State → α → ProbComp ((State × Nat × Nat) × β)} {mdl2 : α → ProbComp β}
    {st2 cy2 : State → α → Nat}
    (hrc1 : RandCps image (some regions) s (Prod.fst <$> joint1) st1 cy1)
    (hle1 : st1 ≤ stTot)
    (hpeq1 : ProbEq (Prod.snd <$> joint1) mdl1)
    (hrc2 : ∀ p ∈ support joint1,
      RandCps image (some regions) p.1.1 (Prod.fst <$> joint2 p.1.1 p.2) (st2 p.1.1 p.2) (cy2 p.1.1 p.2))
    (hpeq2 : ∀ p ∈ support joint1, ProbEq (Prod.snd <$> joint2 p.1.1 p.2) (mdl2 p.2))
    (hbound : ∀ p ∈ support joint1, p.1.2.1 + st2 p.1.1 p.2 ≤ stTot ∧ p.1.2.2 + cy2 p.1.1 p.2 ≤ cyTot) :
    let joint' := do
      let p ← joint1
      let q ← joint2 p.1.1 p.2
      pure ((q.1.1, p.1.2.1 + q.1.2.1, p.1.2.2 + q.1.2.2), q.2)
    RandCps image (some regions) s (Prod.fst <$> joint') stTot cyTot ∧
    ProbEq (Prod.snd <$> joint') (mdl1 >>= mdl2) ∧
    (∀ res ∈ support joint', ∃ p ∈ support joint1, ∃ q ∈ support (joint2 p.1.1 p.2),
      res = ((q.1.1, p.1.2.1 + q.1.2.1, p.1.2.2 + q.1.2.2), q.2)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro res hres
    simp only [support_map, support_bind, support_pure, Set.mem_image, Set.mem_iUnion,
      Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨_, _⟩, ⟨p, hp, q, hq, heq⟩, rfl⟩
    injection heq with h1 _; rw [h1]
    have hb2 := (hrc2 p hp).1 q.1 (by simp only [support_map, Set.mem_image]; exact ⟨q, hq, rfl⟩)
    have hbd := hbound p hp
    dsimp only; exact ⟨by omega, by omega⟩
  · intro totalSteps hle
    refine (hrc1.2 totalSteps (by omega)).trans ?_
    simp only [bind_map_left, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    refine ProbEq.bind_congr_right joint1 _ _ fun p hp => ?_
    have hbd := hbound p hp
    have hstep2 := (hrc2 p hp).2 (totalSteps - p.1.2.1) (by omega)
    have hmap := hstep2.map (fun r : Execution => r.charge p.1.2.2)
    simp only [map_eq_bind_pure_comp, bind_map_left, bind_assoc, pure_bind, Function.comp_apply] at hmap ⊢
    refine hmap.trans ?_
    refine ProbEq.bind_congr_right (joint2 p.1.1 p.2) _ _ fun q _ => ?_
    apply ProbEq.of_eq
    have hsub : totalSteps - p.1.2.1 - q.1.2.1 = totalSteps - (p.1.2.1 + q.1.2.1) := by omega
    rw [hsub]
    congr 1; funext r
    simp only [Function.comp_apply, Execution.charge]
    congr 1; congr 1; omega
  · have h1 : ProbEq (Prod.snd <$> (do
        let p ← joint1
        let q ← joint2 p.1.1 p.2
        pure ((q.1.1, p.1.2.1 + q.1.2.1, p.1.2.2 + q.1.2.2), q.2)))
        (do let p ← joint1; mdl2 p.2) := by
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      refine ProbEq.bind_congr_right joint1 _ _ fun p hp => ?_
      have h := hpeq2 p hp
      rw [map_eq_bind_pure_comp] at h; exact h
    have h2 : (do let p ← joint1; mdl2 p.2) = (Prod.snd <$> joint1) >>= mdl2 := by
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    exact h1.trans (by rw [h2]; exact ProbEq.bind_congr_left hpeq1 mdl2)
  · intro res hres
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hres
    rcases hres with ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩

/-- Pure deterministic joint coupling (`RandCps` + `ProbEq` to `pure a`). -/
theorem joint_of_guardedRuns {α : Type} {regions : MemoryRegions} {image : Image}
    {s t : State} {st cy : Nat} (a : α)
    (hrun : GuardedRuns regions image s t st cy) :
    let joint : ProbComp ((State × Nat × Nat) × α) := pure ((t, st, cy), a)
    RandCps image (some regions) s (Prod.fst <$> joint) st cy ∧
    ProbEq (Prod.snd <$> joint) (pure a) := by
  refine ⟨?_, ?_⟩
  · simpa only [map_pure] using RandCps.of_guardedRuns hrun
  · simp only [map_pure]; exact ProbEq.refl _

private theorem isBabaiSaved_ne_samp {r : Reg} (hr : IsBabaiSaved r) :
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
-- Section 2: `SampleSpecAt` Contract & `towerFifoSupplyOne_of_sampleSub`

/-- Exact joint-coupling specification predicate of `towerSampleCode(lvl, wCur[dstIdx])`. -/
def SampleSpecAt (regions : MemoryRegions) (image : Image) (cfg : TowerConfig) (hm1 : 1 ≤ cfg.m)
    (sb outPtr curEpoch spTower lvl dstIdx ret : Nat)
    (s : State) (arena : TowerArenaState cfg.m) (q : Nat) : Prop :=
  ∃ joint : ProbComp ((State × Nat × Nat) × (Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat)),
    RandCps image (some regions) s (Prod.fst <$> joint)
      (sampleStepBound cfg lvl arena q) (sampleStepBound cfg lvl arena q) ∧
    ProbEq (Prod.snd <$> joint) (towerSampleModel cfg hm1 lvl arena q) ∧
    ∀ p ∈ support joint,
      let st' := p.1.1; let cy := p.1.2.2
      let optW := p.2.1; let arena' := p.2.2.1; let q' := p.2.2.2
      st'.pc = pcAt ret ∧
      MemExcept s st' (SampleWritten cfg sb spTower lvl dstIdx) ∧
      (∀ r, IsBabaiSaved r → st'.getReg r = s.getReg r) ∧
      q' ≤ q ∧ p.1.2.1 ≤ cy ∧
      cy + towerCyPot cfg arena lvl ≤ towerUnitCost cfg lvl + 28 * (q - q') + towerCyPot cfg arena' lvl ∧
      match optW with
      | none => st'.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q' st'
      | some w =>
        st'.getReg .x10 = 1#64 ∧
        q' + 6 * cfg.m ≤ q ∧
        TowerMemValid regions image cfg sb outPtr curEpoch st' arena' q' ∧
        readIntVec st' (sb + wCurOff dstIdx) cfg.m = w ∧
        cfg.lvlMem lvl w ∧ VecRange59 w

/-- Deterministic prologue `[0..10]` of `towerFifoSupplyOneCode` (`11` steps):
saves `ra, wCur[lvl]`, pushes `32` B stack frame, calls `towerSampleCode(lvl + 1, wCur[lvl])`. -/
private theorem supplyOne_prologue {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {myBase sb spTower lvl curEpoch ret : Nat} {B : TowerBases} {s : State}
    (hS : TowerRunnerSlices image myBase B) (hmy : myBase < 2 ^ 17)
    (hStackBuf : BufOk regions image (sb + OFF_TOWER_STACK) 512 true)
    (hspLo : sb + OFF_TOWER_STACK ≤ spTower)
    (hspHi : spTower + 32 ≤ sb + OFF_TOWER_STACK + 0x1000)
    (hspAl : spTower % 8 = 0)
    (hlvl : lvl = 2)
    (hsbEnd : sb + OFF_VEC_SCRATCH_END < 2 ^ 64)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_SUPPLY_ONE))
    (hra : s.getReg .x1 = pcAt ret)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 lvl)
    (hR : TowerRegs cfg sb spTower curEpoch s) :
    ∃ s1 : State, GuardedRuns regions image s s1 11 11 ∧
      s1.pc = pcAt (myBase + TOWER_OFF_SAMPLE) ∧
      MemOnlyIn s s1 spTower (spTower + 32) ∧
      rdW s1 spTower = pcAt ret ∧
      rdW s1 (spTower + 8) = BitVec.ofNat 64 (sb + wCurOff lvl) ∧
      s1.getReg .x1 = pcAt (myBase + TOWER_OFF_SUPPLY_ONE + 11) ∧
      s1.getReg .x10 = BitVec.ofNat 64 (lvl + 1) ∧
      s1.getReg .x11 = BitVec.ofNat 64 (sb + wCurOff lvl) ∧
      s1.getReg .x8 = BitVec.ofNat 64 lvl ∧
      TowerRegs cfg sb (spTower + 32) curEpoch s1 ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x20 → s1.getReg r = s.getReg r) := by
  have hOffW : (spTower - (sb + OFF_TOWER_STACK)) / 8 + 4 ≤ 512 := by omega
  have hSpSub : BufOk regions image spTower 4 true := by
    have := hStackBuf.1; have hsub := bufOk_sub hStackBuf hOffW
    rwa [show sb + OFF_TOWER_STACK + 8 * ((spTower - (sb + OFF_TOWER_STACK)) / 8) = spTower by omega] at hsub
  have hSpLt := hSpSub.lt_pow64
  have hpc0 : s.pc = pcAt (myBase + TOWER_OFF_SUPPLY_ONE + 0) := hpc
  obtain ⟨u1, r1, hpc1, hrd1, hoth1, hr1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.supOne (k := 0) (by rw [towerFifoSupplyOneCode_length]; decide) hpc0) hpc0 hSpSub
      (i := 0) (by decide) (by rw [hR.2.1, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨u2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hS.supOne (k := 1) (by rw [towerFifoSupplyOneCode_length]; decide) hpc1) hpc1 (by decide)
  obtain ⟨u3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hS.supOne (k := 2) (by rw [towerFifoSupplyOneCode_length]; decide) hpc2) hpc2 (by decide)
  obtain ⟨u4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hS.supOne (k := 3) (by rw [towerFifoSupplyOneCode_length]; decide) hpc3) hpc3 (by decide)
  obtain ⟨u5, r5, hpc5, hm5, hx7_5, hr5⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hS.supOne (k := 4) (by rw [towerFifoSupplyOneCode_length]; decide) hpc4) hpc4 (by decide)
  obtain ⟨u6, r6, hpc6, hm6, hx6_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hS.supOne (k := 5) (by rw [towerFifoSupplyOneCode_length]; decide) hpc5) hpc5 (by decide)
  obtain ⟨u7, r7, hpc7, hm7, hx11_7, hr7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hS.supOne (k := 6) (by rw [towerFifoSupplyOneCode_length]; decide) hpc6) hpc6 (by decide)
  have r17 := (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7
  have hm7u1 : u7.mem = u1.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))))
  have hoth7 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x11 → u7.getReg r = s.getReg r := fun r hr =>
    (hr7 r hr.2.2.2).trans ((hr6 r hr.2.1).trans ((hr5 r hr.2.2.1).trans ((hr4 r hr.2.1).trans
      ((hr3 r hr.1).trans ((hr2 r hr.1).trans (hr1 r))))))
  have hx11_7eq : u7.getReg .x11 = BitVec.ofNat 64 (sb + wCurOff lvl) := by
    have h5_2 : u2.getReg .x5 = BitVec.ofNat 64 OFF_VEC_SCRATCH := by
      rw [hx5_2]; decide
    have h5_3 : u3.getReg .x5 = BitVec.ofNat 64 (sb + OFF_VEC_SCRATCH) := by
      rw [hx5_3, hr2 .x27 (by decide), hr1 .x27, hR.2.2.2.2.2.2.2.2, h5_2, bv64_add]
    have h6_4 : u4.getReg .x6 = BitVec.ofNat 64 (512 * lvl) := by
      rw [hx6_4, hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8, hx8]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          show (9 : BitVec 6).toNat = 9 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      omega
    have h7_5 : u5.getReg .x7 = BitVec.ofNat 64 (128 * lvl) := by
      rw [hx7_5, hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8, hx8]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          show (7 : BitVec 6).toNat = 7 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      omega
    have h6_6 : u6.getReg .x6 = BitVec.ofNat 64 (lvl * VEC_STRIDE) := by
      rw [hx6_6, hr5 .x6 (by decide), h6_4, h7_5, bv64_add]
      congr 1; unfold VEC_STRIDE; omega
    rw [hx11_7, hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), h5_3, h6_6, bv64_add]
    congr 1; unfold wCurOff; omega
  obtain ⟨u8, r8, hpc8, hrd8, hoth8, hr8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.supOne (k := 7) (by rw [towerFifoSupplyOneCode_length]; decide) hpc7) hpc7 hSpSub
      (i := 1) (by decide) (by rw [hoth7 .x20 (by decide), hR.2.1, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨u9, r9, hpc9, hm9, hx20_9, hr9⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.supOne (k := 8) (by rw [towerFifoSupplyOneCode_length]; decide) hpc8) hpc8 (by decide)
  obtain ⟨u10, r10, hpc10, hm10, hx10_10, hr10⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.supOne (k := 9) (by rw [towerFifoSupplyOneCode_length]; decide) hpc9) hpc9 (by decide)
  have hpcSmp : pcAt (myBase + TOWER_OFF_SUPPLY_ONE + 10) +
      signExtend21 (relJalOff (TOWER_OFF_SUPPLY_ONE + 10) TOWER_OFF_SAMPLE) =
      pcAt (myBase + TOWER_OFF_SAMPLE) :=
    pcAt_jl myBase (by omega) (by decide) (by decide)
  obtain ⟨u11, r11, hpc11, hm11, hx1_11, hr11⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hS.supOne (k := 10) (by rw [towerFifoSupplyOneCode_length]; decide) hpc10) hpc10 hpcSmp (by decide)
  have rAll := (((r17.thenDo r8).thenDo r9).thenDo r10).thenDo r11
  have hm11u8 : u11.mem = u8.mem := hm11.trans (hm10.trans hm9)
  have hsav : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x20 → u11.getReg r = s.getReg r := fun r hr h1 h20 => by
    have hne := isBabaiSaved_ne_samp hr
    exact (hr11 r h1).trans ((hr10 r hne.2.2.2.1).trans ((hr9 r h20).trans ((hr8 r).trans
      (hoth7 r ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.2.1⟩))))
  have hx20_11 : u11.getReg .x20 = BitVec.ofNat 64 (spTower + 32) := by
    rw [hr11 .x20 (by decide), hr10 .x20 (by decide), hx20_9, hr8 .x20, hoth7 .x20 (by decide),
        hR.2.1, Common.bv64_add_sext12_nat (by decide)]
  refine ⟨u11, rAll, hpc11, ?_, ?_, ?_, hx1_11, ?_, ?_, (hsav .x8 (by decide) (by decide) (by decide)).trans hx8, ?_, hsav⟩
  · intro a ha hd
    have h1 : rdW u11 a = rdW u8 a := by unfold rdW MachineState.getMem; rw [hm11u8]
    rw [h1, hoth8 a ha (by omega)]
    have h2 : rdW u7 a = rdW u1 a := by unfold rdW MachineState.getMem; rw [hm7u1]
    rw [h2, hoth1 a ha (by omega)]
  · have h1 : rdW u11 spTower = rdW u8 spTower := by unfold rdW MachineState.getMem; rw [hm11u8]
    rw [h1, hoth8 spTower (by omega) (by omega)]
    have h2 : rdW u7 spTower = rdW u1 spTower := by unfold rdW MachineState.getMem; rw [hm7u1]
    rw [h2, show spTower = spTower + 8 * 0 by omega, hrd1, hra]
  · have h1 : rdW u11 (spTower + 8) = rdW u8 (spTower + 8) := by unfold rdW MachineState.getMem; rw [hm11u8]
    rw [h1, show spTower + 8 = spTower + 8 * 1 by omega, hrd8, hx11_7eq]
  · rw [hr11 .x10 (by decide), hx10_10, hr9 .x8 (by decide), hr8 .x8, hoth7 .x8 (by decide),
        hx8, Common.bv64_add_sext12_nat (by decide)]
  · rw [hr11 .x11 (by decide), hr10 .x11 (by decide), hr9 .x11 (by decide), hr8 .x11, hx11_7eq]
  · exact ⟨(hsav .x19 (by decide) (by decide) (by decide)).trans hR.1, hx20_11,
      (hsav .x21 (by decide) (by decide) (by decide)).trans hR.2.2.1,
      (hsav .x22 (by decide) (by decide) (by decide)).trans hR.2.2.2.1,
      (hsav .x23 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.1,
      (hsav .x24 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.1,
      (hsav .x25 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.1,
      (hsav .x26 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.1,
      (hsav .x27 (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2⟩

/-- Deterministic epilogue `[32..34]` of `towerFifoSupplyOneCode` (`3` steps):
pops `32` B frame, restores `ra` from `spTower`, returns to `ret` preserving `a0`! -/
private theorem supplyOne_epilogue {regions : MemoryRegions} {image : Image}
    {myBase sb spTower ret : Nat} {B : TowerBases} {s : State}
    (hS : TowerRunnerSlices image myBase B)
    (hStackBuf : BufOk regions image (sb + OFF_TOWER_STACK) 512 true)
    (hspLo : sb + OFF_TOWER_STACK ≤ spTower)
    (hspHi : spTower + 32 ≤ sb + OFF_TOWER_STACK + 0x1000)
    (hspAl : spTower % 8 = 0)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_SUPPLY_ONE + 32))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (spTower + 32))
    (hraMem : rdW s spTower = pcAt ret) :
    ∃ sf : State, GuardedRuns regions image s sf 3 3 ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
      sf.getReg .x10 = s.getReg .x10 ∧
      sf.getReg .x1 = pcAt ret ∧
      sf.getReg .x20 = BitVec.ofNat 64 spTower ∧
      (∀ r, r ≠ .x1 → r ≠ .x20 → sf.getReg r = s.getReg r) := by
  have hOffW : (spTower - (sb + OFF_TOWER_STACK)) / 8 + 4 ≤ 512 := by omega
  have hSpSub : BufOk regions image spTower 4 true := by
    have := hStackBuf.1; have hsub := bufOk_sub hStackBuf hOffW
    rwa [show sb + OFF_TOWER_STACK + 8 * ((spTower - (sb + OFF_TOWER_STACK)) / 8) = spTower by omega] at hsub
  have hSpLt := hSpSub.lt_pow64
  obtain ⟨u1, r1, hpc1, hm1, hx20_1, hr1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.supOne (k := 32) (by rw [towerFifoSupplyOneCode_length]; decide) hpc) hpc (by decide)
  have hx20_1eq : u1.getReg .x20 = BitVec.ofNat 64 spTower := by
    rw [hx20_1, hx20]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (signExtend12 (BitVec.ofInt 12 (-32))).toNat = 2 ^ 64 - 32 by decide]
    omega
  obtain ⟨u2, r2, hpc2, hm2, hx1_2, hr2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.supOne (k := 33) (by rw [towerFifoSupplyOneCode_length]; decide) hpc1) hpc1 hSpSub.toRead
      (i := 0) (by decide) (by rw [hx20_1eq, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  have hx1_2eq : u2.getReg .x1 = pcAt ret := by
    rw [hx1_2, Nat.mul_zero, Nat.add_zero]; unfold rdW MachineState.getMem; rw [hm1]; exact hraMem
  obtain ⟨sf, r3, hpcf, hm3, hr3⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hS.supOne (k := 34) (by rw [towerFifoSupplyOneCode_length]; decide) hpc2) hpc2 hx1_2eq hret
  refine ⟨sf, (r1.thenDo r2).thenDo r3, hpcf, hm3.trans (hm2.trans hm1),
    (hr3 .x10).trans ((hr2 .x10 (by decide)).trans (hr1 .x10 (by decide))),
    (hr3 .x1).trans hx1_2eq, (hr3 .x20).trans ((hr2 .x20 (by decide)).trans hx20_1eq),
    fun r h1 h20 => (hr3 r).trans ((hr2 r h1).trans (hr1 r h20))⟩

/-- Deterministic post-sample step `[11..34]` of `towerFifoSupplyOneCode` (`lvl ∈ {2, 3}`):
handles abort (`a0 = 0`), full-FIFO drop (`a0 = 1`), store-ok (`a0 = 1`, pushes `w` into `ar1.fifo lvl c`),
and store-abort (`a0 = 0`). Zero randomness, `≤ towerLevelOverhead cfg lvl + 29` cycles! -/
private theorem supplyOne_postSample {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {myBase sb outPtr spTower lvl curEpoch ret q1 : Nat}
    {B : TowerBases} {s1 : State} {optW : Option (Fin cfg.m → Int)} {ar1 : TowerArenaState cfg.m}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hCfg : cfg.Valid sb) (hStackBuf : BufOk regions image (sb + OFF_TOWER_STACK) 512 true)
    (hspLo : sb + OFF_TOWER_STACK ≤ spTower)
    (hspHi : spTower + 64 ≤ sb + OFF_TOWER_STACK + 0x1000)
    (hspAl : spTower % 8 = 0)
    (hlvl : lvl = 2)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s1.pc = pcAt (myBase + TOWER_OFF_SUPPLY_ONE + 11))
    (hx8 : s1.getReg .x8 = BitVec.ofNat 64 lvl)
    (hx18 : s1.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl))
    (hR : TowerRegs cfg sb (spTower + 32) curEpoch s1)
    (hraMem : rdW s1 spTower = pcAt ret)
    (hwCurMem : rdW s1 (spTower + 8) = BitVec.ofNat 64 (sb + wCurOff lvl))
    (hRes : match optW with
      | none => s1.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q1 s1
      | some w =>
        s1.getReg .x10 = 1#64 ∧
        TowerMemValid regions image cfg sb outPtr curEpoch s1 ar1 q1 ∧
        readIntVec s1 (sb + wCurOff lvl) cfg.m = w ∧
        cfg.lvlMem (lvl + 1) w ∧ VecRange59 w) :
    let outMdl : Bool × TowerArenaState cfg.m × Nat :=
      match optW with
      | none => (false, ar1, q1)
      | some w =>
        let c := towerCoset cfg lvl w
        let qList := ar1.fifo lvl c
        if qList.length < cfg.fifoCap then
          if towerStoreCheck cfg lvl w then (true, ar1.setFifo lvl c (qList ++ [w]), q1)
          else (false, ar1, q1)
        else (true, ar1, q1)
    ∃ sf : State, GuardedRunsLe regions image s1 sf
        (towerLevelOverhead cfg lvl + 29) (towerLevelOverhead cfg lvl + 29) ∧
      sf.pc = pcAt ret ∧
      MemExcept s1 sf (SampleWritten cfg sb spTower lvl lvl) ∧
      sf.getReg .x1 = pcAt ret ∧
      sf.getReg .x20 = BitVec.ofNat 64 spTower ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x20 → sf.getReg r = s1.getReg r) ∧
      (if outMdl.1 then
        sf.getReg .x10 = 1#64 ∧
        TowerMemValid regions image cfg sb outPtr curEpoch sf outMdl.2.1 q1
       else
        sf.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q1 sf) := by
  have hm1 : 1 ≤ cfg.m := by have := hCfg.hm40; omega
  have hm65 : cfg.m ≤ 65 := by have := hCfg.hmk; have := hCfg.hk65; omega
  have hEnd := hCfg.hArenaEnd
  have hl1 : 1 ≤ lvl := by omega
  have hlL : lvl ≤ cfg.L_f := by have := hCfg.hLf4; omega
  have hOffW : (spTower - (sb + OFF_TOWER_STACK)) / 8 + 8 ≤ 512 := by omega
  have hSp8 : BufOk regions image spTower 8 true := by
    have := hStackBuf.1; have hsub := bufOk_sub hStackBuf hOffW
    rwa [show sb + OFF_TOWER_STACK + 8 * ((spTower - (sb + OFF_TOWER_STACK)) / 8) = spTower by omega] at hsub
  have hSpTop : BufOk regions image (spTower + 32) 4 true := by
    have hsub := bufOk_sub hSp8 (offW := 4) (len := 4) (by decide)
    rwa [show spTower + 8 * 4 = spTower + 32 by omega] at hsub
  have hSpLt := hSp8.lt_pow64
  have hneg24 : BitVec.ofNat 64 (spTower + 32) + signExtend12 (BitVec.ofInt 12 (-24)) =
      BitVec.ofNat 64 (spTower + 8 * 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (signExtend12 (BitVec.ofInt 12 (-24))).toNat = 2 ^ 64 - 24 by decide]
    omega
  have hneg16 : BitVec.ofNat 64 (spTower + 32) + signExtend12 (BitVec.ofInt 12 (-16)) =
      BitVec.ofNat 64 (spTower + 8 * 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
        show (signExtend12 (BitVec.ofInt 12 (-16))).toNat = 2 ^ 64 - 16 by decide]
    omega
  cases optW with
  | none =>
    dsimp only
    rcases hRes with ⟨hx10_0, hAS1⟩
    obtain ⟨u1, r1, hpc1, hm1s, hr1⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hS.supOne (k := 11) (by rw [towerFifoSupplyOneCode_length]; decide) hpc) hpc
        (by rw [hx10_0, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_SUPPLY_ONE) (by omega) (by decide) (by decide))
    obtain ⟨sf, ref, hpcf, hmf, hx10f, hx1f, hx20f, hrf⟩ :=
      supplyOne_epilogue hS hStackBuf hspLo (by omega) hspAl hret hpc1 ((hr1 .x20).trans hR.2.1)
        (by unfold rdW MachineState.getMem; rw [hm1s]; exact hraMem)
    refine ⟨sf, (GuardedRunsLe.of_exact (r1.thenDo ref)).mono (by unfold towerLevelOverhead; omega)
        (by unfold towerLevelOverhead; omega),
      hpcf, MemExcept.of_mem_eq (hmf.trans hm1s) _, hx1f, hx20f,
      fun r _ h1 h20 => (hrf r h1 h20).trans (hr1 r), ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hx10f.trans ((hr1 .x10).trans hx10_0), towerAbortSafe_of_mem_eq hAS1 (hmf.trans hm1s)⟩
  | some w =>
    dsimp only
    rcases hRes with ⟨hx10_1, hMem1, hReadW, hLvlW, hRngW⟩
    have hSt1 := hMem1.hStatic
    have hdl := hCfg.hDescOk lvl hl1 hlL
    dsimp only at hdl
    obtain ⟨ha2, ha55, hsh3, hcsh62, hlo64, hloM, hhi1, hhiM, hloHiA, hWPV, hMbd, hFTlt,
      hFTlo, hFThi, hFTal, hBSlo, hBShi, hBSal, hMPlo, hMPhi, hMPal, hDPlo, hDPhi, hDPal, hMDdisj⟩ := hdl
    set c := towerCoset cfg lvl w
    have hcLt : c < 2 ^ (cfg.desc lvl).a := flagPhiBits_toNat_lt hloHiA (by omega)
    obtain ⟨u1, r1, hpc1, hm1s, hr1⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hS.supOne (k := 11) (by rw [towerFifoSupplyOneCode_length]; decide) hpc) hpc
        (by rw [hx10_1, getReg_x0]; decide)
    obtain ⟨u2, r2, hpc2, hm2, hx10_2, hr2⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.supOne (k := 12) (by rw [towerFifoSupplyOneCode_length]; decide) hpc1) hpc1
        hSp8.toRead (i := 1) (by decide) (by rw [hr1 .x20, hR.2.1, hneg24]) (by decide)
    have hpcH : pcAt (myBase + TOWER_OFF_SUPPLY_ONE + 13) +
        signExtend21 (relJalOff (TOWER_OFF_SUPPLY_ONE + 13) TOWER_OFF_HASH) =
        pcAt (myBase + TOWER_OFF_HASH) :=
      pcAt_jl myBase (by omega) (by decide) (by decide)
    obtain ⟨u3, r3, hpc3, hm3, hx1_3, hr3⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hS.supOne (k := 13) (by rw [towerFifoSupplyOneCode_length]; decide) hpc2) hpc2 hpcH (by decide)
    have hm3s : u3.mem = s1.mem := hm3.trans (hm2.trans hm1s)
    have hsav3 : ∀ r, IsBabaiSaved r → r ≠ .x1 → u3.getReg r = s1.getReg r := fun r hr h1 =>
      (hr3 r h1).trans ((hr2 r (isBabaiSaved_ne_samp hr).2.2.2.1).trans (hr1 r))
    obtain ⟨h1, rh1, hpch1, hmh1, hsavh1, hx10_h1⟩ :=
      towerHashCur_spec (regions := regions) hS hB hmy (hSt1.hDescBuf lvl hlL)
        (by simpa only [LevelDescMem, rdW, MachineState.getMem, hm3s] using hSt1.hDescMem lvl hl1 hlL)
        (hSt1.hFlagBuf lvl hl1 hlL) (hSt1.hWCurBuf lvl (by omega)).toRead
        (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
        hm1 hm65 hcsh62 hlo64 hloM hhi1 hhiM (by rw [hloHiA]; omega) hFTlt
        (fun i hi => by simpa only [rdW, MachineState.getMem, hm3s] using hSt1.hFlagMem lvl hl1 hlL i hi)
        (by unfold TOWER_OFF_SUPPLY_ONE; omega) hpc3 hx1_3
        (by rw [hr3 .x10 (by decide), hx10_2, show spTower + 8 * 1 = spTower + 8 by omega]
            unfold rdW MachineState.getMem; rw [hm1s]; exact hwCurMem)
        ((hsav3 .x18 (by decide) (by decide)).trans hx18)
        ((hsav3 .x25 (by decide) (by decide)).trans hR.2.2.2.2.2.2.1)
    have hmh1s : h1.mem = s1.mem := hmh1.trans hm3s
    have hx10_h1eq : h1.getReg .x10 = BitVec.ofNat 64 c := by
      have hreadEq : readIntVec u3 (sb + wCurOff lvl) cfg.m = w := by
        rw [← hReadW]; exact funext fun j => by unfold readIntVec rdW MachineState.getMem; rw [hm3s]
      rw [hx10_h1, hreadEq]
      apply BitVec.eq_of_toNat_eq; exact (bv64_toNat_eq (BitVec.isLt _)).symm
    have hsavh1_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → h1.getReg r = s1.getReg r := fun r hr h1' =>
      (hsavh1 r hr).trans (hsav3 r hr h1')
    obtain ⟨p1, rp1, hpcp1, hrdp1, hothp1, hrp1⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hS.supOne (k := 14) (by rw [towerFifoSupplyOneCode_length]; decide) hpch1) hpch1 hSp8
        (i := 2) (by decide) (by rw [hsavh1_s .x20 (by decide) (by decide), hR.2.1, hneg16])
    obtain ⟨p2, rp2, hpcp2, hmp2, hx11_p2, hrp2⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hS.supOne (k := 15) (by rw [towerFifoSupplyOneCode_length]; decide) hpcp1) hpcp1 (by decide)
    obtain ⟨p3, rp3, hpcp3, hmp3, hx10_p3, hrp3⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hS.supOne (k := 16) (by rw [towerFifoSupplyOneCode_length]; decide) hpcp2) hpcp2
        (hSt1.hDescBuf lvl hlL) (i := 0) (by decide)
        (by rw [hrp2 .x18 (by decide), hrp1 .x18, hsavh1_s .x18 (by decide) (by decide), hx18,
                sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
    obtain ⟨p4, rp4, hpcp4, hmp4, hx12_p4, hrp4⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hS.supOne (k := 17) (by rw [towerFifoSupplyOneCode_length]; decide) hpcp3) hpcp3 (by decide)
    obtain ⟨p5, rp5, hpcp5, hmp5, hx13_p5, hrp5⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hS.supOne (k := 18) (by rw [towerFifoSupplyOneCode_length]; decide) hpcp4) hpcp4 (by decide)
    have hpcFP : pcAt (myBase + TOWER_OFF_SUPPLY_ONE + 19) +
        signExtend21 (relJalOff (myBase + TOWER_OFF_SUPPLY_ONE + 19) B.fifoPush) = pcAt B.fifoPush :=
      pcAt_jl_abs (by unfold TOWER_OFF_SUPPLY_ONE; omega) (by have := hB.hSmall; omega)
    obtain ⟨p6, rp6, hpcp6, hmp6, hx1_p6, hrp6⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hS.supOne (k := 19) (by rw [towerFifoSupplyOneCode_length]; decide) hpcp5) hpcp5 hpcFP (by decide)
    have rp16 := (((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6)
    have hmp6_p1 : p6.mem = p1.mem := hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans hmp2)))
    have hmo_p6 : MemOnlyIn s1 p6 spTower (spTower + 32) := fun a ha hd => by
      have : rdW p6 a = rdW p1 a := by unfold rdW MachineState.getMem; rw [hmp6_p1]
      rw [this, hothp1 a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmh1s]
    have hsav_p6 : ∀ r, IsBabaiSaved r → r ≠ .x1 → p6.getReg r = s1.getReg r := fun r hr h1' => by
      have hne := isBabaiSaved_ne_samp hr
      exact (hrp6 r h1').trans ((hrp5 r hne.2.2.2.2.2.2.1).trans ((hrp4 r hne.2.2.2.2.2.1).trans
        ((hrp3 r hne.2.2.2.1).trans ((hrp2 r hne.2.2.2.2.1).trans ((hrp1 r).trans (hsavh1_s r hr h1'))))))
    have hmb : levelMetaBytes lvl (cfg.desc lvl).a = 4 * 2 ^ (cfg.desc lvl).a := by
      unfold levelMetaBytes
      have ht : (lvl == 2) = true := by subst hlvl; decide
      rw [ht]; simp only [↓reduceIte]
    have hmbW : levelMetaBytes lvl (cfg.desc lvl).a / 8 = 2 ^ (cfg.desc lvl).a / 2 := by rw [hmb]; omega
    have hpow2 : 2 ∣ 2 ^ (cfg.desc lvl).a := dvd_pow_self 2 (by omega)
    have hdivLt : c / 2 < levelMetaBytes lvl (cfg.desc lvl).a / 8 := by
      rw [hmbW]; omega
    have hFF1 := (hMem1.hFifo lvl hlvl).1.2.2.2 c hcLt
    have hmeta_p6 : rdMeta32 p6 (cfg.desc lvl).metaPtr c = rdMeta32 s1 (cfg.desc lvl).metaPtr c := by
      unfold rdMeta32
      have hdiv : 8 * (c / 2) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
      rw [hmo_p6 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
    have hmeta_all_p6 : ∀ c', c' < 2 ^ (cfg.desc lvl).a → rdMeta32 p6 (cfg.desc lvl).metaPtr c' = rdMeta32 s1 (cfg.desc lvl).metaPtr c' := fun c' hc' => by
      unfold rdMeta32
      have hdiv : 8 * (c' / 2) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
      rw [hmo_p6 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
    obtain ⟨fp, rfp, hpcfp, hmo_fp, hsav_fp, hoth_fp, hres_fp⟩ :=
      fifoPushMeta_spec (regions := regions) (curEpoch := curEpoch) hB.hFifoPush (hSt1.hMetaBuf lvl hl1 hlL)
        hdivLt (lt_of_lt_of_le hcLt (Nat.pow_le_pow_right (by decide) (by omega)))
        (by have := hMem1.hEpochLt; omega) hCfg.hCap1 hCfg.hCap128
        (by rw [hmeta_p6]; exact hFF1.1) (by unfold TOWER_OFF_SUPPLY_ONE; omega) hpcp6 hx1_p6
        (by rw [hrp6 .x10 (by decide), hrp5 .x10 (by decide), hrp4 .x10 (by decide), hx10_p3]
            have : rdW p2 (sb + OFF_LEVEL_DESC + 64 * lvl + 8 * 0) = rdW s1 (sb + OFF_LEVEL_DESC + 64 * lvl) := by
              have h1 : rdW p2 (sb + OFF_LEVEL_DESC + 64 * lvl + 8 * 0) = rdW p1 (sb + OFF_LEVEL_DESC + 64 * lvl) := by
                unfold rdW MachineState.getMem; rw [hmp2, Nat.mul_zero, Nat.add_zero]
              rw [h1, hothp1 _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega)
                  (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK at *; omega)]
              unfold rdW MachineState.getMem; rw [hmh1s]
            rw [this]; exact (hSt1.hDescMem lvl hl1 hlL).1)
        (by rw [hrp6 .x11 (by decide), hrp5 .x11 (by decide), hrp4 .x11 (by decide),
                hrp3 .x11 (by decide), hx11_p2, hrp1 .x10, hx10_h1eq])
        (by rw [hrp6 .x12 (by decide), hrp5 .x12 (by decide), hx12_p4, hrp3 .x24 (by decide),
                hrp2 .x24 (by decide), hrp1 .x24, hsavh1_s .x24 (by decide) (by decide), hR.2.2.2.2.2.1])
        (by rw [hrp6 .x13 (by decide), hx13_p5, hrp4 .x22 (by decide), hrp3 .x22 (by decide),
                hrp2 .x22 (by decide), hrp1 .x22, hsavh1_s .x22 (by decide) (by decide), hR.2.2.2.1])
    have rTo20 : GuardedRunsLe regions image s1 fp (24 * cfg.m + 73) (24 * cfg.m + 73) :=
      ((((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rh1).thenDo
        (GuardedRunsLe.of_exact rp16)).thenDo rfp).mono (by omega) (by omega)
    have hsav_fp_s : ∀ r, IsBabaiSaved r → r ≠ .x1 → fp.getReg r = s1.getReg r := fun r hr h1' =>
      (hsav_fp r hr).trans (hsav_p6 r hr h1')
    have hstCntEq : (fifoState (rdMeta32 p6 (cfg.desc lvl).metaPtr c) curEpoch).2 = (ar1.fifo lvl c).length := by
      rw [hmeta_p6]; exact hFF1.2.1
    rw [hstCntEq] at hres_fp
    have hsp_fp_0 : rdW fp spTower = pcAt ret := by
      rw [hmo_fp spTower (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
      have h1 : rdW p6 spTower = rdW p1 spTower := by unfold rdW MachineState.getMem; rw [hmp6_p1]
      rw [h1, hothp1 spTower (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hmh1s]; exact hraMem
    have hsp_fp_8 : rdW fp (spTower + 8) = BitVec.ofNat 64 (sb + wCurOff lvl) := by
      rw [hmo_fp (spTower + 8) (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
      have h1 : rdW p6 (spTower + 8) = rdW p1 (spTower + 8) := by unfold rdW MachineState.getMem; rw [hmp6_p1]
      rw [h1, hothp1 (spTower + 8) (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hmh1s]; exact hwCurMem
    have hsp_fp_16 : rdW fp (spTower + 16) = BitVec.ofNat 64 c := by
      rw [hmo_fp (spTower + 16) (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)]
      have : rdW p6 (spTower + 16) = rdW p1 (spTower + 16) := by unfold rdW MachineState.getMem; rw [hmp6_p1]
      rw [this, show spTower + 16 = spTower + 8 * 2 by omega, hrdp1, hx10_h1eq]
    by_cases hltCap : (ar1.fifo lvl c).length < cfg.fifoCap
    · -- NOT FULL: compute slotPtr [21..26], call towerStoreVec [27..29], return!
      simp only [hltCap, ↓reduceIte] at hres_fp ⊢
      rcases hres_fp with ⟨hx10_fp1, hx11_tail, hmetaC_fp⟩
      obtain ⟨s0, rs0, hpcs0, hms0, hrs0⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hS.supOne (k := 20) (by rw [towerFifoSupplyOneCode_length]; decide) hpcfp) hpcfp
          (by rw [hx10_fp1, getReg_x0]; decide)
      obtain ⟨s2, rs2, hpcs2, hms2, hx13_s2, hrs2⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hS.supOne (k := 21) (by rw [towerFifoSupplyOneCode_length]; decide) hpcs0) hpcs0 (by decide)
      obtain ⟨s3, rs3, hpcs3, hms3, hx10_s3, hrs3⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hS.supOne (k := 22) (by rw [towerFifoSupplyOneCode_length]; decide) hpcs2) hpcs2
          (hSt1.hDescBuf lvl hlL) (i := 1) (by decide)
          (by rw [hrs2 .x18 (by decide), hrs0 .x18, hsav_fp_s .x18 (by decide) (by decide), hx18,
                  Common.bv64_add_sext12_nat (by decide)]) (by decide)
      obtain ⟨s4, rs4, hpcs4, hms4, hx11_s4, hrs4⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hS.supOne (k := 23) (by rw [towerFifoSupplyOneCode_length]; decide) hpcs3) hpcs3
          hSp8.toRead (i := 2) (by decide)
          (by rw [hrs3 .x20 (by decide), hrs2 .x20 (by decide), hrs0 .x20,
                  hsav_fp_s .x20 (by decide) (by decide), hR.2.1, hneg16]) (by decide)
      obtain ⟨s5, rs5, hpcs5, hms5, hx12_s5, hrs5⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hS.supOne (k := 24) (by rw [towerFifoSupplyOneCode_length]; decide) hpcs4) hpcs4 (by decide)
      obtain ⟨s6, rs6, hpcs6, hms6, hx14_s6, hrs6⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hS.supOne (k := 25) (by rw [towerFifoSupplyOneCode_length]; decide) hpcs5) hpcs5 (by decide)
      have hpcSP : pcAt (myBase + TOWER_OFF_SUPPLY_ONE + 26) +
          signExtend21 (relJalOff (myBase + TOWER_OFF_SUPPLY_ONE + 26) B.fifoSlotPtr) = pcAt B.fifoSlotPtr :=
        pcAt_jl_abs (by unfold TOWER_OFF_SUPPLY_ONE; omega) (by have := hB.hSmall; omega)
      obtain ⟨s7, rs7, hpcs7, hms7, hx1_s7, hrs7⟩ :=
        step_jal_ex (regions := regions) (fetch_of_slice hS.supOne (k := 26) (by rw [towerFifoSupplyOneCode_length]; decide) hpcs6) hpcs6 hpcSP (by decide)
      have rs07 := (((((rs0.thenDo rs2).thenDo rs3).thenDo rs4).thenDo rs5).thenDo rs6).thenDo rs7
      have hms7_fp : s7.mem = fp.mem :=
        hms7.trans (hms6.trans (hms5.trans (hms4.trans (hms3.trans (hms2.trans hms0)))))
      set tailIdx := ((fifoState (rdMeta32 s1 (cfg.desc lvl).metaPtr c) curEpoch).1 + (ar1.fifo lvl c).length) % cfg.fifoCap
      have htailEq : ((fifoState (rdMeta32 p6 (cfg.desc lvl).metaPtr c) curEpoch).1 +
          (ar1.fifo lvl c).length) % cfg.fifoCap = tailIdx := by
        rw [hmeta_p6]
      have htailLt : tailIdx < cfg.fifoCap := Nat.mod_lt _ hCfg.hCap1
      have hSlotInD : (cfg.desc lvl).dataPtr ≤ fifoSlotAddr (cfg.desc lvl).dataPtr cfg.fifoCap cfg.slotWords c tailIdx ∧
          fifoSlotAddr (cfg.desc lvl).dataPtr cfg.fifoCap cfg.slotWords c tailIdx + 8 * cfg.slotWords ≤
            (cfg.desc lvl).dataPtr + levelDataBytes lvl (cfg.desc lvl).a cfg.fifoCap cfg.slotWords := by
        have hdb : levelDataBytes lvl (cfg.desc lvl).a cfg.fifoCap cfg.slotWords =
            cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc lvl).a := by
          unfold levelDataBytes
          have ht : (lvl == 2) = true := by subst hlvl; decide
          rw [ht]; simp only [↓reduceIte]
        have h1' : c * cfg.fifoCap + tailIdx + 1 ≤ 2 ^ (cfg.desc lvl).a * cfg.fifoCap := by
          have h' : (c + 1) * cfg.fifoCap ≤ 2 ^ (cfg.desc lvl).a * cfg.fifoCap := Nat.mul_le_mul_right _ hcLt
          rw [Nat.add_mul, Nat.one_mul] at h'; omega
        have h2' : (c * cfg.fifoCap + tailIdx) * cfg.slotWords + cfg.slotWords ≤
            (2 ^ (cfg.desc lvl).a * cfg.fifoCap) * cfg.slotWords := by
          have h' : (c * cfg.fifoCap + tailIdx + 1) * cfg.slotWords ≤
              (2 ^ (cfg.desc lvl).a * cfg.fifoCap) * cfg.slotWords := Nat.mul_le_mul_right _ h1'
          rw [Nat.add_mul, Nat.one_mul] at h'; exact h'
        have hre : cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc lvl).a =
            8 * ((2 ^ (cfg.desc lvl).a * cfg.fifoCap) * cfg.slotWords) := by ring
        unfold fifoSlotAddr; rw [hdb, hre]; omega
      obtain ⟨sp0, rsp0, hpcsp0, hmsp0, hx10_sp0, hrsp0⟩ :=
        fifoSlotPtr_spec (regions := regions) (dataBase := (cfg.desc lvl).dataPtr) (coset := c) (cap := cfg.fifoCap)
          (slotIdx := tailIdx) (slotWords := cfg.slotWords) hB.hFifoSlotPtr (by omega)
          (by unfold TOWER_OFF_SUPPLY_ONE; omega) hpcs7 hx1_s7
          (by rw [hrs7 .x10 (by decide), hrs6 .x10 (by decide), hrs5 .x10 (by decide),
                  hrs4 .x10 (by decide), hx10_s3]
              have : rdW s2 (sb + OFF_LEVEL_DESC + 64 * lvl + 8 * 1) = rdW s1 (sb + OFF_LEVEL_DESC + 64 * lvl + 8) := by
                have h1 : rdW s2 (sb + OFF_LEVEL_DESC + 64 * lvl + 8 * 1) = rdW fp (sb + OFF_LEVEL_DESC + 64 * lvl + 8) := by
                  unfold rdW MachineState.getMem; rw [hms2, hms0, Nat.mul_one]
                rw [h1, hmo_fp _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega)
                    (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega),
                    hmo_p6 _ (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega)
                    (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK at *; omega)]
              rw [this]; exact (hSt1.hDescMem lvl hl1 hlL).2.1)
          (by rw [hrs7 .x11 (by decide), hrs6 .x11 (by decide), hrs5 .x11 (by decide), hx11_s4]
              have : rdW s3 (spTower + 8 * 2) = rdW fp (spTower + 16) := by
                rw [show spTower + 8 * 2 = spTower + 16 by omega]
                unfold rdW MachineState.getMem; rw [hms3, hms2, hms0]
              rw [this]; exact hsp_fp_16)
          (by rw [hrs7 .x12 (by decide), hrs6 .x12 (by decide), hx12_s5, hrs4 .x22 (by decide),
                  hrs3 .x22 (by decide), hrs2 .x22 (by decide), hrs0 .x22,
                  hsav_fp_s .x22 (by decide) (by decide), hR.2.2.2.1])
          (by rw [hrs7 .x13 (by decide), hrs6 .x13 (by decide), hrs5 .x13 (by decide),
                  hrs4 .x13 (by decide), hrs3 .x13 (by decide), hx13_s2, hrs0 .x11, hx11_tail, htailEq])
          (by rw [hrs7 .x14 (by decide), hx14_s6, hrs5 .x21 (by decide), hrs4 .x21 (by decide),
                  hrs3 .x21 (by decide), hrs2 .x21 (by decide), hrs0 .x21,
                  hsav_fp_s .x21 (by decide) (by decide), hR.2.2.1])
      -- [27..29]: call towerStoreVec(wCur[lvl], slotPtr)
      have hmsp0_fp : sp0.mem = fp.mem := hmsp0.trans hms7_fp
      have hsav_sp0 : ∀ r, IsBabaiSaved r → r ≠ .x1 → sp0.getReg r = s1.getReg r := fun r hr h1' => by
        have hne := isBabaiSaved_ne_samp hr
        exact (hrsp0 r ⟨hne.1, hne.2.2.2.1⟩).trans ((hrs7 r h1').trans ((hrs6 r hne.2.2.2.2.2.2.2).trans
          ((hrs5 r hne.2.2.2.2.2.1).trans ((hrs4 r hne.2.2.2.2.1).trans ((hrs3 r hne.2.2.2.1).trans
            ((hrs2 r hne.2.2.2.2.2.2.1).trans ((hrs0 r).trans (hsav_fp_s r hr h1'))))))))
      obtain ⟨t1, rt1, hpct1, hmt1, hx11_t1, hrt1⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hS.supOne (k := 27) (by rw [towerFifoSupplyOneCode_length]; decide) hpcsp0) hpcsp0 (by decide)
      obtain ⟨t2, rt2, hpct2, hmt2, hx10_t2, hrt2⟩ :=
        step_ld_buf_ex (regions := regions) (fetch_of_slice hS.supOne (k := 28) (by rw [towerFifoSupplyOneCode_length]; decide) hpct1) hpct1
          hSp8.toRead (i := 1) (by decide)
          (by rw [hrt1 .x20 (by decide), hsav_sp0 .x20 (by decide) (by decide), hR.2.1, hneg24]) (by decide)
      have hpcSt : pcAt (myBase + TOWER_OFF_SUPPLY_ONE + 29) +
          signExtend21 (relJalOff (TOWER_OFF_SUPPLY_ONE + 29) TOWER_OFF_STORE) =
          pcAt (myBase + TOWER_OFF_STORE) :=
        pcAt_jl myBase (by omega) (by decide) (by decide)
      obtain ⟨t3, rt3, hpct3, hmt3, hx1_t3, hrt3⟩ :=
        step_jal_ex (regions := regions) (fetch_of_slice hS.supOne (k := 29) (by rw [towerFifoSupplyOneCode_length]; decide) hpct2) hpct2 hpcSt (by decide)
      have hmt3_fp : t3.mem = fp.mem := hmt3.trans (hmt2.trans (hmt1.trans hmsp0_fp))
      have hsav_t3 : ∀ r, IsBabaiSaved r → r ≠ .x1 → t3.getReg r = s1.getReg r := fun r hr h1' => by
        have hne := isBabaiSaved_ne_samp hr
        exact (hrt3 r h1').trans ((hrt2 r hne.2.2.2.1).trans ((hrt1 r hne.2.2.2.2.1).trans (hsav_sp0 r hr h1')))
      let slotPtr := fifoSlotAddr (cfg.desc lvl).dataPtr cfg.fifoCap cfg.slotWords c tailIdx
      have hSlotBuf : BufOk regions image slotPtr (wordsPerVec (cfg.babai lvl).B) true := by
        have hdb : levelDataBytes lvl (cfg.desc lvl).a cfg.fifoCap cfg.slotWords / 8 =
            (2 ^ (cfg.desc lvl).a * cfg.fifoCap) * cfg.slotWords := by
          unfold levelDataBytes
          have ht : (lvl == 2) = true := by subst hlvl; decide
          rw [ht]; simp only [↓reduceIte]
          have hre : cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc lvl).a =
              8 * ((2 ^ (cfg.desc lvl).a * cfg.fifoCap) * cfg.slotWords) := by ring
          rw [hre]; omega
        have hleW : wordsPerVec (cfg.babai lvl).B ≤ cfg.slotWords := hWPV
        have h1' : (c * cfg.fifoCap + tailIdx) * cfg.slotWords + wordsPerVec (cfg.babai lvl).B ≤
            levelDataBytes lvl (cfg.desc lvl).a cfg.fifoCap cfg.slotWords / 8 := by
          rw [hdb]
          have h' : (c + 1) * cfg.fifoCap ≤ 2 ^ (cfg.desc lvl).a * cfg.fifoCap := Nat.mul_le_mul_right _ hcLt
          rw [Nat.add_mul, Nat.one_mul] at h'
          have h'' : (c * cfg.fifoCap + tailIdx + 1) * cfg.slotWords ≤
              (2 ^ (cfg.desc lvl).a * cfg.fifoCap) * cfg.slotWords := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h''; omega
        exact bufOk_sub (hSt1.hDataBuf lvl hl1 hlL) h1'
      have hfpStatic : TowerStaticValid regions image cfg sb outPtr t3 := by
        apply towerStaticValid_of_memExcept hSt1
        intro a ha hnotW
        have h1 : rdW t3 a = rdW fp a := by unfold rdW MachineState.getMem; rw [hmt3_fp]
        rw [h1, hmo_fp a ha (by
          by_contra hIn; push Not at hIn; apply hnotW; exact towerWritten_of_meta hCfg hl1 hlL ⟨by omega, by omega⟩), hmo_p6 a ha (by
          by_contra hIn; push Not at hIn; apply hnotW; apply towerWritten_of_stack
          unfold InRange; omega)]
      have hWShEq : sb + OFF_W_TMP1 + 1280 = sb + OFF_W_SHIFT := by unfold OFF_W_TMP1 OFF_W_SHIFT; omega
      obtain ⟨st1, rst1, hpcst1, hframe_st1, hsav_st1, hres_st1⟩ :=
        towerStoreVec_spec (regions := regions) hS hB hmy (hfpStatic.hDescBuf lvl hlL)
          (hfpStatic.hDescMem lvl hl1 hlL) hSpTop (hfpStatic.hWCurBuf lvl (by omega)).toRead
          (by rw [hWShEq]; exact hfpStatic.hWShiftBuf)
          (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
          (by rw [hWShEq]; unfold OFF_W_SHIFT REGION_C_OFF at *; omega)
          (hfpStatic.hBabaiBuf lvl hl1 hlL) hSlotBuf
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
          (hfpStatic.hBabaiMem lvl hl1 hlL) hMbd
          hm1 hm65 (by omega) (by unfold TOWER_OFF_SUPPLY_ONE; omega) hpct3 hx1_t3
          (by rw [hrt3 .x10 (by decide), hx10_t2]
              have : rdW t1 (spTower + 8 * 1) = rdW fp (spTower + 8) := by
                rw [show spTower + 8 * 1 = spTower + 8 by omega]
                unfold rdW MachineState.getMem; rw [hmt1, hmsp0_fp]
              rw [this]; exact hsp_fp_8)
          (by rw [hrt3 .x11 (by decide), hrt2 .x11 (by decide), hx11_t1, hx10_sp0])
          ((hsav_t3 .x18 (by decide) (by decide)).trans hx18)
          ((hsav_t3 .x19 (by decide) (by decide)).trans hR.1)
          ((hsav_t3 .x20 (by decide) (by decide)).trans hR.2.1)
          ((hsav_t3 .x25 (by decide) (by decide)).trans hR.2.2.2.2.2.2.1)
      -- [30] JAL 30 → 32 + epilogue [32..34]
      obtain ⟨j0, rj0, hpcj0, hmj0, hrj0⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hS.supOne (k := 30) (by rw [towerFifoSupplyOneCode_length]; decide) hpcst1) hpcst1
          (pcAt_jl (myBase + TOWER_OFF_SUPPLY_ONE) (by omega) (by decide) (by decide))
      have hsp_j0 : rdW j0 spTower = pcAt ret := by
        have h1 : rdW j0 spTower = rdW st1 spTower := by unfold rdW MachineState.getMem; rw [hmj0]
        rw [h1, hframe_st1 spTower (by omega) (by omega) (by rw [hWShEq]; unfold OFF_W_SHIFT OFF_TOWER_STACK at *; omega)
            (by unfold REGION_C_OFF OFF_TOWER_STACK at *; omega)]
        have h2 : rdW t3 spTower = rdW fp spTower := by unfold rdW MachineState.getMem; rw [hmt3_fp]
        exact h2.trans hsp_fp_0
      obtain ⟨sf, ref, hpcf, hmf, hx10f, hx1f, hx20f, hrf⟩ :=
        supplyOne_epilogue hS hStackBuf hspLo (by omega) hspAl hret hpcj0
          ((hrj0 .x20).trans ((hsav_st1 .x20 (by decide)).trans ((hsav_t3 .x20 (by decide) (by decide)).trans hR.2.1)))
          hsp_j0
      have rFull : GuardedRunsLe regions image s1 sf (towerLevelOverhead cfg lvl + 29) (towerLevelOverhead cfg lvl + 29) :=
        ((((((rTo20.thenDo (GuardedRunsLe.of_exact rs07)).thenDo (GuardedRunsLe.of_exact rsp0)).thenDo
          (GuardedRunsLe.of_exact ((rt1.thenDo rt2).thenDo rt3))).thenDo rst1).thenDo
          (GuardedRunsLe.of_exact (rj0.thenDo ref))).mono
          (by unfold towerLevelOverhead towerStoreCyc; omega)
          (by unfold towerLevelOverhead towerStoreCyc; omega))
      have hMemExc : MemExcept s1 sf (SampleWritten cfg sb spTower lvl lvl) := by
        intro a ha hnotW
        have h1 : rdW sf a = rdW st1 a := by unfold rdW MachineState.getMem; rw [hmf, hmj0]
        rw [h1, hframe_st1 a ha
            (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
            (by rw [hWShEq]; by_contra hIn; push Not at hIn; apply hnotW
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hIn.1, by unfold OFF_W_SHIFT OFF_W_DEC at *; omega⟩))))))
            (by by_contra hIn; push Not at hIn; apply hnotW
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, lvl, hl1, hlL, Or.inr ⟨by omega, by omega⟩⟩))))))]
        have h2 : rdW t3 a = rdW fp a := by unfold rdW MachineState.getMem; rw [hmt3_fp]
        rw [h2, hmo_fp a ha (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, lvl, hl1, hlL, Or.inl ⟨by omega, by omega⟩⟩))))))]
        exact hmo_p6 a ha (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨hIn.1, by omega⟩)))
      have hvEq : (fun j : Fin cfg.m => (BitVec.sshiftRight (rdW t3 (sb + wCurOff lvl + 8 * j.val)) (cfg.desc lvl).shift).toInt) =
          (fun j : Fin cfg.m => w j / (2 ^ (cfg.desc lvl).shift : Int)) := funext fun j => by
        have hrdW : rdW t3 (sb + wCurOff lvl + 8 * j.val) = rdW s1 (sb + wCurOff lvl + 8 * j.val) := by
          have h1 : rdW t3 (sb + wCurOff lvl + 8 * j.val) = rdW fp (sb + wCurOff lvl + 8 * j.val) := by
            unfold rdW MachineState.getMem; rw [hmt3_fp]
          rw [h1, hmo_fp _ (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
              (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega),
              hmo_p6 _ (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF at *; omega)
              (by unfold wCurOff OFF_VEC_SCRATCH OFF_TOWER_STACK at *; omega)]
        rw [hrdW]
        have hwj : (rdW s1 (sb + wCurOff lvl + 8 * j.val)).toInt = w j := congrFun hReadW j
        have hdvd : (2 ^ (cfg.desc lvl).shift : Int) ∣ (rdW s1 (sb + wCurOff lvl + 8 * j.val)).toInt := by
          rw [hwj]; exact hCfg.hLvlDiv lvl hl1 hlL w hLvlW j
        rw [(sshiftRight_of_dvd_pow2 hsh3 hdvd).1, hwj]
      rw [hvEq] at hres_st1
      refine ⟨sf, rFull, hpcf, hMemExc, hx1f, hx20f,
        fun r hr h1' h20' => (hrf r h1' h20').trans ((hrj0 r).trans ((hsav_st1 r hr).trans (hsav_t3 r hr h1'))), ?_⟩
      have hAS_sf : TowerAbortSafe cfg sb curEpoch q1 sf :=
        towerAbortSafe_of_fifoMeta hCfg (towerAbortSafe_of_memValid hMem1) hlvl hcLt
          (fun a ha _ _ hnotM hnotD => by
            have h1 : rdW sf a = rdW st1 a := by unfold rdW MachineState.getMem; rw [hmf, hmj0]
            rw [h1, hframe_st1 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
              (by rw [hWShEq]; unfold OFF_W_SHIFT REGION_C_OFF at *; omega)
              (by dsimp only [slotPtr]; omega)]
            have h2 : rdW t3 a = rdW fp a := by unfold rdW MachineState.getMem; rw [hmt3_fp]
            rw [h2, hmo_fp a ha (by omega)]; exact hmo_p6 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega))
          (fun c' hc' hne => by
            unfold rdMeta32
            have hdiv : 8 * (c' / 2) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
            have h1 : rdW sf ((cfg.desc lvl).metaPtr + 8 * (c' / 2)) = rdW st1 ((cfg.desc lvl).metaPtr + 8 * (c' / 2)) := by unfold rdW MachineState.getMem; rw [hmf, hmj0]
            rw [h1, hframe_st1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
              (by rw [hWShEq]; unfold OFF_W_SHIFT REGION_C_OFF at *; omega)
              (by dsimp only [slotPtr]; omega)]
            have h2 : rdW t3 ((cfg.desc lvl).metaPtr + 8 * (c' / 2)) = rdW fp ((cfg.desc lvl).metaPtr + 8 * (c' / 2)) := by unfold rdW MachineState.getMem; rw [hmt3_fp]
            rw [h2]; exact (hoth_fp c' (by rw [hmbW]; omega) hne).trans (hmeta_all_p6 c' hc'))
          (by unfold rdMeta32
              have hdiv : 8 * (c / 2) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
              have h1 : rdW sf ((cfg.desc lvl).metaPtr + 8 * (c / 2)) = rdW st1 ((cfg.desc lvl).metaPtr + 8 * (c / 2)) := by unfold rdW MachineState.getMem; rw [hmf, hmj0]
              rw [h1, hframe_st1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                (by rw [hWShEq]; unfold OFF_W_SHIFT REGION_C_OFF at *; omega)
                (by omega)]
              have h2 : rdW t3 ((cfg.desc lvl).metaPtr + 8 * (c / 2)) = rdW fp ((cfg.desc lvl).metaPtr + 8 * (c / 2)) := by unfold rdW MachineState.getMem; rw [hmt3_fp]
              rw [h2]; change fifoEpoch (rdMeta32 fp (cfg.desc lvl).metaPtr c) ≤ _; rw [hmetaC_fp, hmeta_p6]
              unfold fifoEpoch packFifoMeta; have := hMem1.hEpochLt; have := hCfg.hCap128; have := hFF1.1
              rw [bv64_toNat_eq (by omega)]; omega)
          (by have hqDir : ∀ off, off < 32 → rdW sf (sb + OFF_QCNT256 + off) = rdW s1 (sb + OFF_QCNT256 + off) := fun off ho => by
                have h1 : rdW sf (sb + OFF_QCNT256 + off) = rdW st1 (sb + OFF_QCNT256 + off) := by unfold rdW MachineState.getMem; rw [hmf, hmj0]
                rw [h1, hframe_st1 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega) (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)
                  (by rw [hWShEq]; unfold OFF_QCNT256 OFF_W_SHIFT at *; omega) (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)]
                have h2 : rdW t3 (sb + OFF_QCNT256 + off) = rdW fp (sb + OFF_QCNT256 + off) := by unfold rdW MachineState.getMem; rw [hmt3_fp]
                rw [h2, hmo_fp _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega) (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)]
                exact hmo_p6 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega) (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)
              rw [hqDir 0 (by decide), hqDir 8 (by decide), hqDir 16 (by decide), hqDir 24 (by decide)]; exact hMem1.hQcnt)
      unfold towerStoreCheck
      by_cases hl1Ok : (∑ j : Fin cfg.m, (w j / (2 ^ (cfg.desc lvl).shift : Int)).natAbs) ≤ 2 ^ 60
      · simp only [hl1Ok, decide_true, Bool.true_and, ↓reduceIte] at hres_st1 ⊢
        cases hEnc : (cfg.babai lvl).encode (fun j => w j / (2 ^ (cfg.desc lvl).shift : Int)) with
        | none =>
          rw [hEnc] at hres_st1
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hx10f.trans ((hrj0 .x10).trans hres_st1), hAS_sf⟩
        | some p =>
          rw [hEnc] at hres_st1
          simp only [Option.isSome_some, ↓reduceIte]
          refine ⟨hx10f.trans ((hrj0 .x10).trans hres_st1.1), ?_⟩
          apply towerMemValid_fifo_push hMem1 hlvl hcLt hltCap
            (fun a ha hnotTW => hMemExc a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten hspLo (by omega) hm65 hSW))
            (fun a ha hreg1 hreg2 hnotM hnotS => by
              have h1 : rdW sf a = rdW st1 a := by unfold rdW MachineState.getMem; rw [hmf, hmj0]
              rw [h1, hframe_st1 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                (by rw [hWShEq]; unfold OFF_W_SHIFT REGION_C_OFF at *; omega)
                (by dsimp only [slotPtr, tailIdx]; omega)]
              have h2 : rdW t3 a = rdW fp a := by unfold rdW MachineState.getMem; rw [hmt3_fp]
              rw [h2, hmo_fp a ha (by omega)]; exact hmo_p6 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega))
            (fun c' hc' hne => by
              unfold rdMeta32; have hdiv : 8 * (c' / 2) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
              have h1 : rdW sf ((cfg.desc lvl).metaPtr + 8 * (c' / 2)) = rdW st1 ((cfg.desc lvl).metaPtr + 8 * (c' / 2)) := by unfold rdW MachineState.getMem; rw [hmf, hmj0]
              rw [h1, hframe_st1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                (by rw [hWShEq]; unfold OFF_W_SHIFT REGION_C_OFF at *; omega)
                (by dsimp only [slotPtr]; omega)]
              have h2 : rdW t3 ((cfg.desc lvl).metaPtr + 8 * (c' / 2)) = rdW fp ((cfg.desc lvl).metaPtr + 8 * (c' / 2)) := by unfold rdW MachineState.getMem; rw [hmt3_fp]
              rw [h2]; exact (hoth_fp c' (by rw [hmbW]; omega) hne).trans (hmeta_all_p6 c' hc'))
            (by unfold rdMeta32; have hdiv : 8 * (c / 2) < levelMetaBytes lvl (cfg.desc lvl).a := by rw [hmb]; omega
                have h1 : rdW sf ((cfg.desc lvl).metaPtr + 8 * (c / 2)) = rdW st1 ((cfg.desc lvl).metaPtr + 8 * (c / 2)) := by unfold rdW MachineState.getMem; rw [hmf, hmj0]
                rw [h1, hframe_st1 _ (by omega) (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega)
                  (by rw [hWShEq]; unfold OFF_W_SHIFT REGION_C_OFF at *; omega)
                  (by dsimp only [slotPtr]; omega)]
                have h2 : rdW t3 ((cfg.desc lvl).metaPtr + 8 * (c / 2)) = rdW fp ((cfg.desc lvl).metaPtr + 8 * (c / 2)) := by unfold rdW MachineState.getMem; rw [hmt3_fp]
                rw [h2]; change rdMeta32 fp (cfg.desc lvl).metaPtr c = _; rw [hmetaC_fp, hmeta_p6]; rfl)
            hLvlW hRngW rfl (tier1Safe_of_l1_bound (cfg.babai lvl) _ hMbd hl1Ok)
            hEnc (packedMemEq_of_mem_eq hres_st1.2 fun i _ => by unfold rdW MachineState.getMem; rw [hmf, hmj0])
            hAS_sf.1
      · simp only [hl1Ok, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hres_st1 ⊢
        exact ⟨hx10f.trans ((hrj0 .x10).trans hres_st1), hAS_sf⟩
    · -- FULL: drop cleanly [20] → [31] a0 = 1 → epilogue [32..34]
      simp only [hltCap, ↓reduceIte] at hres_fp ⊢
      rcases hres_fp with ⟨hx10_fp0, hmfp_p6⟩
      obtain ⟨s0, rs0, hpcs0, hms0, hrs0⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hS.supOne (k := 20) (by rw [towerFifoSupplyOneCode_length]; decide) hpcfp) hpcfp
          (by rw [hx10_fp0, getReg_x0]) (pcAt_br (myBase + TOWER_OFF_SUPPLY_ONE) (by omega) (by decide) (by decide))
      obtain ⟨s2, rs2, hpcs2, hms2, hx10_s2, hrs2⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hS.supOne (k := 31) (by rw [towerFifoSupplyOneCode_length]; decide) hpcs0) hpcs0 (by decide)
      obtain ⟨sf, ref, hpcf, hmf, hx10f, hx1f, hx20f, hrf⟩ :=
        supplyOne_epilogue hS hStackBuf hspLo (by omega) hspAl hret hpcs2
          ((hrs2 .x20 (by decide)).trans ((hrs0 .x20).trans ((hsav_fp_s .x20 (by decide) (by decide)).trans hR.2.1)))
          (by unfold rdW MachineState.getMem; rw [hms2, hms0]; exact hsp_fp_0)
      have hmo_sf : MemOnlyIn s1 sf spTower (spTower + 32) := fun a ha hd => by
        have h1 : rdW sf a = rdW fp a := by unfold rdW MachineState.getMem; rw [hmf, hms2, hms0]
        rw [h1]; unfold rdW MachineState.getMem; rw [hmfp_p6]
        exact hmo_p6 a ha hd
      have hMemExc : MemExcept s1 sf (SampleWritten cfg sb spTower lvl lvl) := fun a ha hnotW =>
        hmo_sf a ha (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨hIn.1, by omega⟩)))
      refine ⟨sf, (rTo20.thenDo (GuardedRunsLe.of_exact ((rs0.thenDo rs2).thenDo ref))).mono
          (by unfold towerLevelOverhead; omega) (by unfold towerLevelOverhead; omega),
        hpcf, hMemExc, hx1f, hx20f,
        fun r hr h1' h20' => (hrf r h1' h20').trans ((hrs2 r (isBabaiSaved_ne_samp hr).2.2.2.1).trans
          ((hrs0 r).trans (hsav_fp_s r hr h1'))),
        hx10f.trans (hx10_s2.trans (sext12_ofNat (by decide))), ?_⟩
      apply towerMemValid_of_nonArenaWrite hMem1
        (fun a ha hnotTW => hMemExc a ha fun hSW => hnotTW (sampleWritten_sub_towerWritten hspLo (by omega) hm65 hSW))
        (fun a ha hreg1 _ => hmo_sf a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega))
        (by have hq : ∀ off, off < 32 → rdW sf (sb + OFF_QCNT256 + off) = rdW s1 (sb + OFF_QCNT256 + off) := fun off ho =>
              hmo_sf _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
                (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)
            rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]
            exact hMem1.hQcnt)

private theorem instructionCycles_pos (i : Instruction) : 1 ≤ instructionCycles i := by
  cases i with
  | base op => cases op <;> (dsimp only [instructionCycles]; decide)
  | word op _ _ _ => cases op <;> (dsimp only [instructionCycles]; decide)
  | sraiw _ _ _ => dsimp only [instructionCycles]; decide

private theorem guardedRuns_steps_le_cycles {regions : MemoryRegions} {image : Image}
    {s t : State} {st cy : Nat} (h : GuardedRuns regions image s t st cy) : st ≤ cy := by
  have haux : ∀ n s0, (execute image n s0 (some regions)).exit = .unfinished →
      n ≤ (execute image n s0 (some regions)).cycles := by
    intro n; induction n with
    | zero => intro _ _; exact Nat.zero_le _
    | succ n ih =>
      intro s0 hex; unfold execute at hex ⊢
      cases hf : fetch image s0 with
      | none => simp only [hf] at hex; unfold fetchFault at hex; split_ifs at hex <;> cases hex
      | some instr =>
        by_cases he : instr = .base .ECALL
        · subst he; simp only [hf, haltResult] at hex; split_ifs at hex <;> cases hex
        · simp only [hf] at hex ⊢
          cases ha : instructionMemoryAllowed (some regions) image s0 instr with
          | false => simp only [ha] at hex; cases hex
          | true =>
            simp only [ha] at hex ⊢
            cases ho : ordinaryStep s0 instr with
            | none => simp only [ho] at hex; cases hex
            | some next =>
              simp only [ho, Execution.charge] at hex ⊢
              have := ih next hex; have := instructionCycles_pos instr; omega
  have h0 := h 0; rw [Nat.add_zero] at h0; have hle := haux st s (by rw [h0]; rfl); rw [h0] at hle; exact hle

/-- Parameterized `RandCps` + `ProbEq` spec of `towerFifoSupplyOneCode` (`lvl ∈ {2, 3}`). -/
theorem towerFifoSupplyOne_of_sampleSub {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {hm1 : 1 ≤ cfg.m} {myBase sb outPtr spTower lvl curEpoch ret q : Nat}
    {B : TowerBases} {s : State} {arena : TowerArenaState cfg.m}
    (hS : TowerRunnerSlices image myBase B) (hB : B.SlicesOk image) (hmy : myBase < 2 ^ 17)
    (hMem : TowerMemValid regions image cfg sb outPtr curEpoch s arena q)
    (hspLo : sb + OFF_TOWER_STACK ≤ spTower) (hspHi : spTower + 64 ≤ sb + OFF_TOWER_STACK + 0x1000)
    (hspAl : spTower % 8 = 0) (hlvl : lvl = 2) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_SUPPLY_ONE)) (hra : s.getReg .x1 = pcAt ret)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 lvl) (hx18 : s.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl))
    (hR : TowerRegs cfg sb spTower curEpoch s)
    (hSub : ∀ s1, s1.pc = pcAt (myBase + TOWER_OFF_SAMPLE) →
      s1.getReg .x1 = pcAt (myBase + TOWER_OFF_SUPPLY_ONE + 11) →
      s1.getReg .x10 = BitVec.ofNat 64 (lvl + 1) → s1.getReg .x11 = BitVec.ofNat 64 (sb + wCurOff lvl) →
      TowerRegs cfg sb (spTower + 32) curEpoch s1 → TowerMemValid regions image cfg sb outPtr curEpoch s1 arena q →
      SampleSpecAt regions image cfg hm1 sb outPtr curEpoch (spTower + 32) (lvl + 1) lvl
        (myBase + TOWER_OFF_SUPPLY_ONE + 11) s1 arena q) :
    ∃ joint : ProbComp ((State × Nat × Nat) × (Bool × TowerArenaState cfg.m × Nat)),
      RandCps image (some regions) s (Prod.fst <$> joint)
        (supplyStepBound cfg lvl arena q) (supplyStepBound cfg lvl arena q) ∧
      ProbEq (Prod.snd <$> joint) (towerSupplyOneModel cfg hm1 lvl arena q) ∧
      ∀ p ∈ support joint,
        let st' := p.1.1; let cy := p.1.2.2; let ok := p.2.1; let arena' := p.2.2.1; let q' := p.2.2.2
        st'.pc = pcAt ret ∧ MemExcept s st' (SampleWritten cfg sb spTower lvl lvl) ∧
        (∀ r, IsBabaiSaved r → st'.getReg r = s.getReg r) ∧ q' ≤ q ∧ p.1.2.1 ≤ cy ∧
        cy + towerCyPot cfg arena (lvl + 1) ≤
          towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl + 40 + 28 * (q - q') + towerCyPot cfg arena' (lvl + 1) ∧
        (if ok then st'.getReg .x10 = 1#64 ∧ TowerMemValid regions image cfg sb outPtr curEpoch st' arena' q'
         else st'.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch q' st') := by
  classical
  have hSt := hMem.hStatic; have hCfg := hSt.hCfg
  have hm65 : cfg.m ≤ 65 := by have := hCfg.hmk; have := hCfg.hk65; omega
  have hEnd := hCfg.hArenaEnd
  obtain ⟨s1, rPro, hpc1, hmo1, hra1, hwCur1, hx1_1, hx10_1, hx11_1, hx8_1, hR1, hsav1⟩ :=
    supplyOne_prologue hS hmy hSt.hStackBuf hspLo (by omega) hspAl hlvl
      (by unfold OFF_VEC_SCRATCH_END REGION_C_OFF at *; omega) hpc hra hx8 hR
  have hMem1 : TowerMemValid regions image cfg sb outPtr curEpoch s1 arena q :=
    towerMemValid_of_nonArenaWrite hMem
      (fun a ha hnotTW => hmo1 a ha (by by_contra hIn; push Not at hIn; apply hnotTW; exact towerWritten_of_stack ⟨by omega, by omega⟩))
      (fun a ha hreg1 _ => hmo1 a ha (by unfold OFF_TOWER_STACK REGION_C_OFF at *; omega))
      (by have hq : ∀ off, off < 32 → rdW s1 (sb + OFF_QCNT256 + off) = rdW s (sb + OFF_QCNT256 + off) := fun off ho =>
            hmo1 _ (by unfold OFF_QCNT256 REGION_C_OFF at *; omega)
              (by unfold OFF_QCNT256 OFF_TOWER_STACK at *; omega)
          rw [hq 0 (by decide), hq 8 (by decide), hq 16 (by decide), hq 24 (by decide)]
          exact hMem.hQcnt)
  obtain ⟨jSub, hrcSub, hpeqSub, hsupSub⟩ := hSub s1 hpc1 hx1_1 hx10_1 hx11_1 hR1 hMem1
  let postMdl (r : Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :
      Bool × TowerArenaState cfg.m × Nat :=
    match r.1 with
    | none => (false, r.2.1, r.2.2)
    | some w =>
      let c := towerCoset cfg lvl w
      let qList := r.2.1.fifo lvl c
      if qList.length < cfg.fifoCap then
        if towerStoreCheck cfg lvl w then (true, r.2.1.setFifo lvl c (qList ++ [w]), r.2.2)
        else (false, r.2.1, r.2.2)
      else (true, r.2.1, r.2.2)
  have hPostAll : ∀ p ∈ support jSub,
      ∃ sf stP cyP, stP ≤ towerLevelOverhead cfg lvl + 29 ∧ cyP ≤ towerLevelOverhead cfg lvl + 29 ∧
        GuardedRuns regions image p.1.1 sf stP cyP ∧
        sf.pc = pcAt ret ∧
        MemExcept p.1.1 sf (SampleWritten cfg sb spTower lvl lvl) ∧
        sf.getReg .x1 = pcAt ret ∧
        sf.getReg .x20 = BitVec.ofNat 64 spTower ∧
        (∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x20 → sf.getReg r = p.1.1.getReg r) ∧
        (if (postMdl p.2).1 then
          sf.getReg .x10 = 1#64 ∧
          TowerMemValid regions image cfg sb outPtr curEpoch sf (postMdl p.2).2.1 p.2.2.2
         else sf.getReg .x10 = 0#64 ∧ TowerAbortSafe cfg sb curEpoch p.2.2.2 sf) := by
    intro p hp
    obtain ⟨hpcp, hmemp, hsavp, _, _, _, hresp⟩ := hsupSub p hp
    have hsp0 : rdW p.1.1 spTower = pcAt ret :=
      (hmemp.rdW_eq (by have := hSt.hStackBuf.lt_pow64; omega)
        (sampleWritten_not_stack_below hm65 (by omega) hspLo (by omega) (by omega))).trans hra1
    have hsp8 : rdW p.1.1 (spTower + 8) = BitVec.ofNat 64 (sb + wCurOff lvl) :=
      (hmemp.rdW_eq (by have := hSt.hStackBuf.lt_pow64; omega)
        (sampleWritten_not_stack_below hm65 (by omega) (by omega) (by omega) (by omega))).trans hwCur1
    obtain ⟨sf, rPost, hpcf, hmemf, hx1f, hx20f, hrf, hresf⟩ :=
      supplyOne_postSample (regions := regions) (cfg := cfg) (outPtr := outPtr) (q1 := p.2.2.2)
        (optW := p.2.1) (ar1 := p.2.2.1)
        hS hB hmy hCfg hSt.hStackBuf hspLo hspHi hspAl hlvl hret hpcp
        ((hsavp .x8 (by decide)).trans hx8_1)
        ((hsavp .x18 (by decide)).trans ((hsav1 .x18 (by decide) (by decide) (by decide)).trans hx18))
        (towerRegs_of_babaiSaved hR1 hsavp) hsp0 hsp8
        (by cases hopt : p.2.1 with
            | none => rw [hopt] at hresp; exact hresp
            | some w =>
              rw [hopt] at hresp
              exact ⟨hresp.1, hresp.2.2.1, hresp.2.2.2.1, hresp.2.2.2.2.1, hresp.2.2.2.2.2⟩)
    rcases rPost with ⟨stP, cyP, hstP, hcyP, hrunP⟩
    refine ⟨sf, stP, cyP, hstP, hcyP, hrunP, hpcf, hmemf, hx1f, hx20f, hrf, ?_⟩
    rcases p with ⟨pst, opt, ar1, q1⟩
    cases opt with
    | none => simpa only [postMdl] using hresf
    | some w => simpa only [postMdl] using hresf
  let pickPost (st : State) (mdl : Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :
      State × Nat × Nat :=
    if h : ∃ p ∈ support jSub, p.1.1 = st ∧ p.2 = mdl then
      let hP := hPostAll h.choose h.choose_spec.1
      (hP.choose, hP.choose_spec.choose, hP.choose_spec.choose_spec.choose)
    else (st, 0, 0)
  let joint2 (st : State) (mdl : Option (Fin cfg.m → Int) × TowerArenaState cfg.m × Nat) :
      ProbComp ((State × Nat × Nat) × (Bool × TowerArenaState cfg.m × Nat)) :=
    pure (pickPost st mdl, postMdl mdl)
  have hJ12 := joint_bind_tight (regions := regions) (image := image) (joint2 := joint2)
    (stTot := towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl + 29 + 28 * q +
      (towerMaxPotFrom cfg (lvl + 1) - towerCyPot cfg arena (lvl + 1)))
    (cyTot := towerUnitCost cfg (lvl + 1) + towerLevelOverhead cfg lvl + 29 + 28 * q +
      (towerMaxPotFrom cfg (lvl + 1) - towerCyPot cfg arena (lvl + 1)))
    (st2 := fun _ _ => towerLevelOverhead cfg lvl + 29)
    (cy2 := fun _ _ => towerLevelOverhead cfg lvl + 29)
    (mdl2 := fun r => pure (postMdl r))
    hrcSub (by unfold sampleStepBound; omega) hpeqSub
    (fun p hp => by
      have hex : ∃ p0 ∈ support jSub, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
      dsimp only [joint2, pickPost]; simp only [hex, ↓reduceDIte]
      have hspec := (hPostAll hex.choose hex.choose_spec.1).choose_spec.choose_spec.choose_spec
      have hrcP := (RandCps.of_guardedRuns hspec.2.2.1).mono hspec.1 hspec.2.1
      exact Eq.mp (congrArg (fun x => RandCps image (some regions) x _ _ _) hex.choose_spec.2.1) hrcP)
    (fun _ _ => by dsimp only [joint2]; rw [map_pure]; exact ProbEq.refl _)
    (fun p hp => by
      have hsub := hsupSub p hp
      have hpot := towerCyPot_le_maxPotFrom cfg p.2.2.1 (lvl + 1)
      have hpot0 := towerCyPot_le_maxPotFrom cfg arena (lvl + 1)
      exact ⟨by omega, by omega⟩)
  have hPre := joint_det_pre_ex rPro hJ12.1 hJ12.2.1
  have hMdlEq : (towerSampleModel cfg hm1 (lvl + 1) arena q >>= fun r => pure (postMdl r)) =
      towerSupplyOneModel cfg hm1 lvl arena q := by
    unfold towerSupplyOneModel
    congr 1; funext r
    rcases r with ⟨opt, ar1, q1⟩
    cases opt with
    | none => rfl
    | some w => dsimp only [postMdl]; split_ifs <;> rfl
  refine ⟨_, hPre.1.mono (by unfold supplyStepBound; omega) (by unfold supplyStepBound; omega),
    hPre.2.1.trans (ProbEq.of_eq hMdlEq), fun res hres => ?_⟩
  obtain ⟨q0, hq0, hres2, hres1, hstEq, hcyEq⟩ := hPre.2.2 res hres
  obtain ⟨p, hp, q2, hq2, hq0Eq⟩ := hJ12.2.2 q0 hq0
  have hsub := hsupSub p hp
  have hex : ∃ p0 ∈ support jSub, p0.1.1 = p.1.1 ∧ p0.2 = p.2 := ⟨p, hp, rfl, rfl⟩
  dsimp only [joint2] at hq2
  simp only [support_pure, Set.mem_singleton_iff] at hq2
  subst hq2; subst hq0Eq
  have hspec := (hPostAll hex.choose hex.choose_spec.1).choose_spec.choose_spec.choose_spec
  have heqS : hex.choose.1.1 = p.1.1 := hex.choose_spec.2.1
  have heqM : hex.choose.2 = p.2 := hex.choose_spec.2.2
  dsimp only [pickPost] at hres1 hstEq hcyEq; simp only [hex, ↓reduceDIte] at hres1 hstEq hcyEq
  rw [hres1, hres2, hstEq, hcyEq]; dsimp only
  have hPotEq : towerCyPot cfg (postMdl p.2).2.1 (lvl + 1) = towerCyPot cfg p.2.2.1 (lvl + 1) := by
    dsimp only [postMdl]; cases p.2.1 with | none => rfl | some w => dsimp only; split_ifs <;> rfl
  have hQ2Eq : (postMdl p.2).2.2 = p.2.2.2 := by
    dsimp only [postMdl]; cases p.2.1 with | none => rfl | some w => dsimp only; split_ifs <;> rfl
  have hstLe : (hPostAll hex.choose hex.choose_spec.1).choose_spec.choose ≤
      (hPostAll hex.choose hex.choose_spec.1).choose_spec.choose_spec.choose :=
    guardedRuns_steps_le_cycles hspec.2.2.1
  refine ⟨hspec.2.2.2.1, ?_, ?_, by rw [hQ2Eq]; exact hsub.2.2.2.1, by omega, by rw [hQ2Eq, hPotEq]; omega, ?_⟩
  · have hm1 : MemExcept s s1 (SampleWritten cfg sb spTower lvl lvl) := fun a ha hnotW =>
      hmo1 a ha (by by_contra hIn; push Not at hIn; apply hnotW; exact Or.inr (Or.inr (Or.inl ⟨hIn.1, by omega⟩)))
    have hm2 : MemExcept s1 p.1.1 (SampleWritten cfg sb spTower lvl lvl) := fun a ha hnotW =>
      hsub.2.1.rdW_eq ha fun hSW => hnotW (sampleWritten_mono (by omega) (by omega) (Or.inl rfl) hSW)
    have hm3 : MemExcept p.1.1 _ (SampleWritten cfg sb spTower lvl lvl) :=
      Eq.mp (congrArg (fun x => MemExcept x _ (SampleWritten cfg sb spTower lvl lvl)) heqS) hspec.2.2.2.2.1
    exact hm1.trans (hm2.trans hm3)
  · intro r hr
    by_cases h1 : r = .x1
    · subst h1; exact hspec.2.2.2.2.2.1.trans hra.symm
    · by_cases h20 : r = .x20
      · subst h20; exact hspec.2.2.2.2.2.2.1.trans hR.2.1.symm
      · exact (hspec.2.2.2.2.2.2.2.1 r hr h1 h20).trans (by rw [heqS]; exact (hsub.2.2.1 r hr).trans (hsav1 r hr h1 h20))
  · have hfin := Eq.mp (congrArg (fun m =>
      if (postMdl m).1 then _ ∧ TowerMemValid regions image cfg sb outPtr curEpoch _ (postMdl m).2.1 m.2.2
      else _ ∧ TowerAbortSafe cfg sb curEpoch m.2.2 _) heqM) hspec.2.2.2.2.2.2.2.2
    rw [hQ2Eq]; exact hfin
-- Section 3: Deterministic Prologue & Epilogue of `towerSampleCode`

/-- Deterministic prologue `[0..18]` of `towerSampleCode` (`lvl ≤ L_f`, `19` steps). -/
theorem towerSample_prologue {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {myBase sb spTower lvl dstIdx curEpoch ret : Nat} {B : TowerBases} {s : State}
    (hS : TowerRunnerSlices image myBase B) (hCfg : cfg.Valid sb)
    (hStackBuf : BufOk regions image (sb + OFF_TOWER_STACK) 512 true)
    (hspLo : sb + OFF_TOWER_STACK ≤ spTower) (hspHi : spTower + 48 ≤ sb + OFF_TOWER_STACK + 0x1000)
    (hspAl : spTower % 8 = 0) (hlvl2 : 2 ≤ lvl) (hlvlL : lvl ≤ cfg.L_f) (_hdst : dstIdx ≤ 13)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_SAMPLE)) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 lvl) (hx11 : s.getReg .x11 = BitVec.ofNat 64 (sb + wCurOff dstIdx))
    (hR : TowerRegs cfg sb spTower curEpoch s) :
    ∃ s1 : State, GuardedRuns regions image s s1 19 19 ∧
      s1.pc = pcAt (myBase + TOWER_OFF_SAMPLE + if 3 ≤ lvl then 19 else 50) ∧
      MemOnlyIn s s1 spTower (spTower + 48) ∧ rdW s1 spTower = pcAt ret ∧
      rdW s1 (spTower + 8) = s.getReg .x8 ∧ rdW s1 (spTower + 16) = s.getReg .x9 ∧
      rdW s1 (spTower + 24) = s.getReg .x18 ∧ rdW s1 (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl) ∧
      s1.getReg .x8 = BitVec.ofNat 64 lvl ∧
      s1.getReg .x9 = BitVec.ofNat 64 (sb + wCurOff dstIdx) ∧
      s1.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl) ∧
      TowerRegs cfg sb (spTower + 48) curEpoch s1 ∧
      (∀ r, IsBabaiSaved r → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x20 → s1.getReg r = s.getReg r) := by
  have hLf13 := hCfg.hLf13
  have hEnd := hCfg.hArenaEnd
  have hOffW : (spTower - (sb + OFF_TOWER_STACK)) / 8 + 6 ≤ 512 := by omega
  have hSp6 : BufOk regions image spTower 6 true := by
    have := hStackBuf.1; have hsub := bufOk_sub hStackBuf hOffW
    rwa [show sb + OFF_TOWER_STACK + 8 * ((spTower - (sb + OFF_TOWER_STACK)) / 8) = spTower by omega] at hsub
  have hSpLt := hSp6.lt_pow64
  have hpc0 : s.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 0) := hpc
  obtain ⟨u1, r1, hpc1, hm1, hr1⟩ :=
    step_bltu_nt_ex (regions := regions) (fetch_of_slice hS.sample (k := 0) (by rw [towerSampleCode_length]; decide) hpc0) hpc0
      (by rw [hR.2.2.2.2.1, hx10, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
  obtain ⟨u2, r2, hpc2, hrd2, hoth2, hr2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 1) (by rw [towerSampleCode_length]; decide) hpc1) hpc1 hSp6
      (i := 0) (by decide) (by rw [hr1 .x20, hR.2.1, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero])
  obtain ⟨u3, r3, hpc3, hrd3, hoth3, hr3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 2) (by rw [towerSampleCode_length]; decide) hpc2) hpc2 hSp6
      (i := 1) (by decide) (by rw [hr2 .x20, hr1 .x20, hR.2.1, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨u4, r4, hpc4, hrd4, hoth4, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 3) (by rw [towerSampleCode_length]; decide) hpc3) hpc3 hSp6
      (i := 2) (by decide) (by rw [hr3 .x20, hr2 .x20, hr1 .x20, hR.2.1, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨u5, r5, hpc5, hrd5, hoth5, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 4) (by rw [towerSampleCode_length]; decide) hpc4) hpc4 hSp6
      (i := 3) (by decide) (by rw [hr4 .x20, hr3 .x20, hr2 .x20, hr1 .x20, hR.2.1, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨u6, r6, hpc6, hm6, hx8_6, hr6⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 5) (by rw [towerSampleCode_length]; decide) hpc5) hpc5 (by decide)
  obtain ⟨u7, r7, hpc7, hm7, hx9_7, hr7⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hS.sample (k := 6) (by rw [towerSampleCode_length]; decide) hpc6) hpc6 (by decide)
  obtain ⟨u8, r8, hpc8, hm8, hx5_8, hr8⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hS.sample (k := 7) (by rw [towerSampleCode_length]; decide) hpc7) hpc7 (by decide)
  obtain ⟨u9, r9, hpc9, hm9, hx18_9, hr9⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hS.sample (k := 8) (by rw [towerSampleCode_length]; decide) hpc8) hpc8 (by decide)
  have r19 := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
  have hm9u5 : u9.mem = u5.mem := hm9.trans (hm8.trans (hm7.trans hm6))
  have hoth9 : ∀ r, r ≠ .x5 ∧ r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x18 → u9.getReg r = s.getReg r := fun r hr =>
    (hr9 r hr.2.2.2).trans ((hr8 r hr.1).trans ((hr7 r hr.2.2.1).trans ((hr6 r hr.2.1).trans
      ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))))))
  have hx8_9 : u9.getReg .x8 = BitVec.ofNat 64 lvl :=
    (hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans
      (hx8_6.trans ((hr5 .x10).trans ((hr4 .x10).trans ((hr3 .x10).trans ((hr2 .x10).trans ((hr1 .x10).trans hx10))))))))
  have hx9_9 : u9.getReg .x9 = BitVec.ofNat 64 (sb + wCurOff dstIdx) :=
    (hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans
      (hx9_7.trans ((hr6 .x11 (by decide)).trans ((hr5 .x11).trans ((hr4 .x11).trans
        ((hr3 .x11).trans ((hr2 .x11).trans ((hr1 .x11).trans hx11))))))))
  have hx18_9eq : u9.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl) := by
    have h5_8 : u8.getReg .x5 = BitVec.ofNat 64 (64 * lvl) := by
      rw [hx5_8, hr7 .x8 (by decide), hx8_6, hr5 .x10, hr4 .x10, hr3 .x10, hr2 .x10, hr1 .x10, hx10]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          show (6 : BitVec 6).toNat = 6 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hx18_9, hr8 .x26 (by decide), hr7 .x26 (by decide), hr6 .x26 (by decide), hr5 .x26,
        hr4 .x26, hr3 .x26, hr2 .x26, hr1 .x26, hR.2.2.2.2.2.2.2.1, h5_8, bv64_add]
  obtain ⟨v1, rv1, hpcv1, hmv1, hx5_v1, hrv1⟩ :=
    step_lui_ex (regions := regions) (fetch_of_slice hS.sample (k := 9) (by rw [towerSampleCode_length]; decide) hpc9) hpc9 (by decide)
  obtain ⟨v2, rv2, hpcv2, hmv2, hx5_v2, hrv2⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hS.sample (k := 10) (by rw [towerSampleCode_length]; decide) hpcv1) hpcv1 (by decide)
  obtain ⟨v3, rv3, hpcv3, hmv3, hx6_v3, hrv3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hS.sample (k := 11) (by rw [towerSampleCode_length]; decide) hpcv2) hpcv2 (by decide)
  obtain ⟨v4, rv4, hpcv4, hmv4, hx7_v4, hrv4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hS.sample (k := 12) (by rw [towerSampleCode_length]; decide) hpcv3) hpcv3 (by decide)
  obtain ⟨v5, rv5, hpcv5, hmv5, hx6_v5, hrv5⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hS.sample (k := 13) (by rw [towerSampleCode_length]; decide) hpcv4) hpcv4 (by decide)
  obtain ⟨v6, rv6, hpcv6, hmv6, hx5_v6, hrv6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hS.sample (k := 14) (by rw [towerSampleCode_length]; decide) hpcv5) hpcv5 (by decide)
  have hoth_v6 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 → v6.getReg r = u9.getReg r := fun r hr =>
    (hrv6 r hr.1).trans ((hrv5 r hr.2.1).trans ((hrv4 r hr.2.2).trans ((hrv3 r hr.2.1).trans
      ((hrv2 r hr.1).trans (hrv1 r hr.1)))))
  have hx5_v6eq : v6.getReg .x5 = BitVec.ofNat 64 (sb + wCurOff lvl) := by
    have h1 : v1.getReg .x5 = BitVec.ofNat 64 OFF_VEC_SCRATCH := by rw [hx5_v1]; decide
    have h2 : v2.getReg .x5 = BitVec.ofNat 64 (sb + OFF_VEC_SCRATCH) := by
      rw [hx5_v2, hrv1 .x27 (by decide), hoth9 .x27 (by decide), hR.2.2.2.2.2.2.2.2, h1, bv64_add]
    have h3 : v3.getReg .x6 = BitVec.ofNat 64 (512 * lvl) := by
      rw [hx6_v3, hrv2 .x8 (by decide), hrv1 .x8 (by decide), hx8_9]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          show (9 : BitVec 6).toNat = 9 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      omega
    have h4 : v4.getReg .x7 = BitVec.ofNat 64 (128 * lvl) := by
      rw [hx7_v4, hrv3 .x8 (by decide), hrv2 .x8 (by decide), hrv1 .x8 (by decide), hx8_9]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega),
          show (7 : BitVec 6).toNat = 7 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      omega
    have h5 : v5.getReg .x6 = BitVec.ofNat 64 (lvl * VEC_STRIDE) := by
      rw [hx6_v5, hrv4 .x6 (by decide), h3, h4, bv64_add]; congr 1; unfold VEC_STRIDE; omega
    rw [hx5_v6, hrv5 .x5 (by decide), hrv4 .x5 (by decide), hrv3 .x5 (by decide), h2, h5, bv64_add]
    congr 1; unfold wCurOff; omega
  obtain ⟨v7, rv7, hpcv7, hrdv7, hothv7, hrv7⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 15) (by rw [towerSampleCode_length]; decide) hpcv6) hpcv6 hSp6
      (i := 4) (by decide) (by rw [hoth_v6 .x20 (by decide), hoth9 .x20 (by decide), hR.2.1, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨v8, rv8, hpcv8, hmv8, hx20_v8, hrv8⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.sample (k := 16) (by rw [towerSampleCode_length]; decide) hpcv7) hpcv7 (by decide)
  obtain ⟨v9, rv9, hpcv9, hmv9, hx5_v9, hrv9⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hS.sample (k := 17) (by rw [towerSampleCode_length]; decide) hpcv8) hpcv8 (by decide)
  have rv19 := (((((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6).thenDo rv7).thenDo rv8).thenDo rv9
  have hmv6_u5 : v6.mem = u5.mem :=
    hmv6.trans (hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans (hmv1.trans hm9u5)))))
  have hmv9_v7 : v9.mem = v7.mem := hmv9.trans hmv8
  have hmo_v9 : MemOnlyIn s v9 spTower (spTower + 48) := fun a ha hd => by
    have h1 : rdW v9 a = rdW v7 a := by unfold rdW MachineState.getMem; rw [hmv9_v7]
    rw [h1, hothv7 a ha (by omega)]
    have h2 : rdW v6 a = rdW u5 a := by unfold rdW MachineState.getMem; rw [hmv6_u5]
    rw [h2, hoth5 a ha (by omega), hoth4 a ha (by omega), hoth3 a ha (by omega), hoth2 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hm1]
  have hsaved_mem : rdW v9 spTower = pcAt ret ∧ rdW v9 (spTower + 8) = s.getReg .x8 ∧
      rdW v9 (spTower + 16) = s.getReg .x9 ∧ rdW v9 (spTower + 24) = s.getReg .x18 ∧
      rdW v9 (spTower + 32) = BitVec.ofNat 64 (sb + wCurOff lvl) := by
    have hf : ∀ off, off < 32 → rdW v9 (spTower + off) = rdW u5 (spTower + off) := fun off ho => by
      have h1 : rdW v9 (spTower + off) = rdW v7 (spTower + off) := by unfold rdW MachineState.getMem; rw [hmv9_v7]
      rw [h1, hothv7 _ (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hmv6_u5]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show spTower = spTower + 0 by omega, hf 0 (by decide), Nat.add_zero,
          hoth5 spTower (by omega) (by omega), hoth4 spTower (by omega) (by omega),
          hoth3 spTower (by omega) (by omega), show spTower = spTower + 8 * 0 by omega, hrd2, hr1 .x1, hra]
    · rw [hf 8 (by decide), hoth5 _ (by omega) (by omega), hoth4 _ (by omega) (by omega),
          show spTower + 8 = spTower + 8 * 1 by omega, hrd3, hr2 .x8, hr1 .x8]
    · rw [hf 16 (by decide), hoth5 _ (by omega) (by omega),
          show spTower + 16 = spTower + 8 * 2 by omega, hrd4, hr3 .x9, hr2 .x9, hr1 .x9]
    · rw [hf 24 (by decide), show spTower + 24 = spTower + 8 * 3 by omega, hrd5, hr4 .x18, hr3 .x18, hr2 .x18, hr1 .x18]
    · have h1 : rdW v9 (spTower + 32) = rdW v7 (spTower + 32) := by unfold rdW MachineState.getMem; rw [hmv9_v7]
      rw [h1, show spTower + 32 = spTower + 8 * 4 by omega, hrdv7, hx5_v6eq]
  have hsav_v9 : ∀ r, IsBabaiSaved r → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x20 → v9.getReg r = s.getReg r :=
    fun r hr h8 h9 h18 h20 => by
      have hne := isBabaiSaved_ne_samp hr
      exact (hrv9 r hne.1).trans ((hrv8 r h20).trans ((hrv7 r).trans
        ((hoth_v6 r ⟨hne.1, hne.2.1, hne.2.2.1⟩).trans (hoth9 r ⟨hne.1, h8, h9, h18⟩))))
  have hx8_v9 : v9.getReg .x8 = BitVec.ofNat 64 lvl :=
    (hrv9 .x8 (by decide)).trans ((hrv8 .x8 (by decide)).trans ((hrv7 .x8).trans ((hoth_v6 .x8 (by decide)).trans hx8_9)))
  have hx9_v9 : v9.getReg .x9 = BitVec.ofNat 64 (sb + wCurOff dstIdx) :=
    (hrv9 .x9 (by decide)).trans ((hrv8 .x9 (by decide)).trans ((hrv7 .x9).trans ((hoth_v6 .x9 (by decide)).trans hx9_9)))
  have hx18_v9 : v9.getReg .x18 = BitVec.ofNat 64 (sb + OFF_LEVEL_DESC + 64 * lvl) :=
    (hrv9 .x18 (by decide)).trans ((hrv8 .x18 (by decide)).trans ((hrv7 .x18).trans ((hoth_v6 .x18 (by decide)).trans hx18_9eq)))
  have hx20_v9 : v9.getReg .x20 = BitVec.ofNat 64 (spTower + 48) := by
    rw [hrv9 .x20 (by decide), hx20_v8, hrv7 .x20, hoth_v6 .x20 (by decide), hoth9 .x20 (by decide),
        hR.2.1, Common.bv64_add_sext12_nat (by decide)]
  have hx5_v9eq : v9.getReg .x5 = 3#64 := hx5_v9.trans (sext12_ofNat (by decide))
  by_cases h3 : 3 ≤ lvl
  · obtain ⟨f, rf, hpcf, hmf, hrf⟩ :=
      step_bltu_nt_ex (regions := regions) (fetch_of_slice hS.sample (k := 18) (by rw [towerSampleCode_length]; decide) hpcv9) hpcv9
        (by rw [hx8_v9, hx5_v9eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
    refine ⟨f, (r19.thenDo rv19).thenDo rf, by simp only [h3, ↓reduceIte]; exact hpcf,
      hmo_v9.trans (MemOnlyIn.of_mem_eq hmf _ _),
      by unfold rdW MachineState.getMem; rw [hmf]; exact hsaved_mem.1,
      by unfold rdW MachineState.getMem; rw [hmf]; exact hsaved_mem.2.1,
      by unfold rdW MachineState.getMem; rw [hmf]; exact hsaved_mem.2.2.1,
      by unfold rdW MachineState.getMem; rw [hmf]; exact hsaved_mem.2.2.2.1,
      by unfold rdW MachineState.getMem; rw [hmf]; exact hsaved_mem.2.2.2.2,
      (hrf .x8).trans hx8_v9, (hrf .x9).trans hx9_v9, (hrf .x18).trans hx18_v9,
      ⟨(hrf .x19).trans ((hsav_v9 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.1),
       (hrf .x20).trans hx20_v9,
       (hrf .x21).trans ((hsav_v9 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.1),
       (hrf .x22).trans ((hsav_v9 .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.1),
       (hrf .x23).trans ((hsav_v9 .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.2.1),
       (hrf .x24).trans ((hsav_v9 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.1),
       (hrf .x25).trans ((hsav_v9 .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.1),
       (hrf .x26).trans ((hsav_v9 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.1),
       (hrf .x27).trans ((hsav_v9 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2)⟩,
      fun r hr h8 h9 h18 h20 => (hrf r).trans (hsav_v9 r hr h8 h9 h18 h20)⟩
  · obtain ⟨f, rf, hpcf, hmf, hrf⟩ :=
      step_bltu_taken_ex (regions := regions) (fetch_of_slice hS.sample (k := 18) (by rw [towerSampleCode_length]; decide) hpcv9) hpcv9
        (by rw [hx8_v9, hx5_v9eq, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
        (pcAt_br (myBase + TOWER_OFF_SAMPLE) (by omega) (by decide) (by decide))
    refine ⟨f, (r19.thenDo rv19).thenDo rf, by simp only [h3, ↓reduceIte]; exact hpcf,
      hmo_v9.trans (MemOnlyIn.of_mem_eq hmf _ _),
      by unfold rdW MachineState.getMem; rw [hmf]; exact hsaved_mem.1,
      by unfold rdW MachineState.getMem; rw [hmf]; exact hsaved_mem.2.1,
      by unfold rdW MachineState.getMem; rw [hmf]; exact hsaved_mem.2.2.1,
      by unfold rdW MachineState.getMem; rw [hmf]; exact hsaved_mem.2.2.2.1,
      by unfold rdW MachineState.getMem; rw [hmf]; exact hsaved_mem.2.2.2.2,
      (hrf .x8).trans hx8_v9, (hrf .x9).trans hx9_v9, (hrf .x18).trans hx18_v9,
      ⟨(hrf .x19).trans ((hsav_v9 .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.1),
       (hrf .x20).trans hx20_v9,
       (hrf .x21).trans ((hsav_v9 .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.1),
       (hrf .x22).trans ((hsav_v9 .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.1),
       (hrf .x23).trans ((hsav_v9 .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.2.1),
       (hrf .x24).trans ((hsav_v9 .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.1),
       (hrf .x25).trans ((hsav_v9 .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.1),
       (hrf .x26).trans ((hsav_v9 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.1),
       (hrf .x27).trans ((hsav_v9 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR.2.2.2.2.2.2.2.2)⟩,
      fun r hr h8 h9 h18 h20 => (hrf r).trans (hsav_v9 r hr h8 h9 h18 h20)⟩

/-- Deterministic epilogue `[74..79]` of `towerSampleCode` (`6` steps):
pops `48` B stack frame, restores `ra, s0, s1, s2`, returns to `ret` preserving `a0`! -/
theorem towerSample_epilogue {regions : MemoryRegions} {image : Image}
    {myBase sb spTower ret : Nat} {B : TowerBases} {s s0 : State}
    (hS : TowerRunnerSlices image myBase B)
    (hStackBuf : BufOk regions image (sb + OFF_TOWER_STACK) 512 true)
    (hspLo : sb + OFF_TOWER_STACK ≤ spTower)
    (hspHi : spTower + 48 ≤ sb + OFF_TOWER_STACK + 0x1000)
    (hspAl : spTower % 8 = 0)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (myBase + TOWER_OFF_SAMPLE + 74))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (spTower + 48))
    (hra0 : s0.getReg .x1 = pcAt ret)
    (hx20_0 : s0.getReg .x20 = BitVec.ofNat 64 spTower)
    (hsavMem : rdW s spTower = pcAt ret ∧ rdW s (spTower + 8) = s0.getReg .x8 ∧
      rdW s (spTower + 16) = s0.getReg .x9 ∧ rdW s (spTower + 24) = s0.getReg .x18)
    (hOth : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 → r ≠ .x20 →
      s.getReg r = s0.getReg r) :
    ∃ sf : State, GuardedRuns regions image s sf 6 6 ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧ sf.getReg .x10 = s.getReg .x10 ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s0.getReg r) := by
  have hOffW : (spTower - (sb + OFF_TOWER_STACK)) / 8 + 6 ≤ 512 := by omega
  have hSp6 : BufOk regions image spTower 6 true := by
    have := hStackBuf.1; have hsub := bufOk_sub hStackBuf hOffW
    rwa [show sb + OFF_TOWER_STACK + 8 * ((spTower - (sb + OFF_TOWER_STACK)) / 8) = spTower by omega] at hsub
  have hSpLt := hSp6.lt_pow64
  obtain ⟨u1, r1, hpc1, hm1, hx20_1, hr1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hS.sample (k := 74) (by rw [towerSampleCode_length]; decide) hpc) hpc (by decide)
  have hx20_1eq : u1.getReg .x20 = BitVec.ofNat 64 spTower := by
    rw [hx20_1, hx20]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        show (signExtend12 (BitVec.ofInt 12 (-48))).toNat = 2 ^ 64 - 48 by decide]
    omega
  obtain ⟨u2, r2, hpc2, hm2, hx1_2, hr2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 75) (by rw [towerSampleCode_length]; decide) hpc1) hpc1 hSp6.toRead
      (i := 0) (by decide) (by rw [hx20_1eq, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨u3, r3, hpc3, hm3, hx8_3, hr3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 76) (by rw [towerSampleCode_length]; decide) hpc2) hpc2 hSp6.toRead
      (i := 1) (by decide) (by rw [hr2 .x20 (by decide), hx20_1eq, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u4, r4, hpc4, hm4, hx9_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 77) (by rw [towerSampleCode_length]; decide) hpc3) hpc3 hSp6.toRead
      (i := 2) (by decide) (by rw [hr3 .x20 (by decide), hr2 .x20 (by decide), hx20_1eq, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨u5, r5, hpc5, hm5, hx18_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hS.sample (k := 78) (by rw [towerSampleCode_length]; decide) hpc4) hpc4 hSp6.toRead
      (i := 3) (by decide) (by rw [hr4 .x20 (by decide), hr3 .x20 (by decide), hr2 .x20 (by decide), hx20_1eq, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  have hx1_5 : u5.getReg .x1 = pcAt ret := by
    rw [hr5 .x1 (by decide), hr4 .x1 (by decide), hr3 .x1 (by decide), hx1_2, Nat.mul_zero, Nat.add_zero]
    unfold rdW MachineState.getMem; rw [hm1]; exact hsavMem.1
  obtain ⟨sf, r6, hpcf, hm6, hr6⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hS.sample (k := 79) (by rw [towerSampleCode_length]; decide) hpc5) hpc5 hx1_5 hret
  have hmsf : sf.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  refine ⟨sf, ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6, hpcf, hmsf,
    (hr6 .x10).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans
      ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans (hr1 .x10 (by decide)))))),
    fun r hr => ?_⟩
  by_cases h1 : r = .x1
  · subst h1; exact (hr6 .x1).trans (hx1_5.trans hra0.symm)
  · by_cases h8 : r = .x8
    · subst h8; rw [hr6 .x8, hr5 .x8 (by decide), hr4 .x8 (by decide), hx8_3, show spTower + 8 * 1 = spTower + 8 by omega]
      unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hsavMem.2.1
    · by_cases h9 : r = .x9
      · subst h9; rw [hr6 .x9, hr5 .x9 (by decide), hx9_4, show spTower + 8 * 2 = spTower + 16 by omega]
        unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]; exact hsavMem.2.2.1
      · by_cases h18 : r = .x18
        · subst h18; rw [hr6 .x18, hx18_5, show spTower + 8 * 3 = spTower + 24 by omega]
          unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]; exact hsavMem.2.2.2
        · by_cases h20 : r = .x20
          · subst h20
            exact (hr6 .x20).trans ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans
              ((hr3 .x20 (by decide)).trans ((hr2 .x20 (by decide)).trans (hx20_1eq.trans hx20_0.symm)))))
          · exact (hr6 r).trans ((hr5 r h18).trans ((hr4 r h9).trans ((hr3 r h8).trans
              ((hr2 r h1).trans ((hr1 r h20).trans (hOth r hr h1 h8 h9 h18 h20))))))

end Submission.Tower

