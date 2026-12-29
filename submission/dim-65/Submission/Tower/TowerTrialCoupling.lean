import Submission.Tower.TowerTrialCore

/-!
# Real-to-Ideal Tower Coupling & Product-State Definitions (`TowerTrialCoupling`)

Provides:
1. Product-state predicates & skeletons (`IsGoodLvlDist`, `IsGoodCosetDist`, `HiSkel`, `FullSkel`,
   `hiArenaPMF`, `fullArenaPMF`, `combPMF`, `condCoset_isGood`, `combPMF_isGood`).
2. Zero-slack `min 1` + write-only `nCalls` real-to-ideal coupling (`real_sample_le_ideal`,
   `real_towerRun_le_ideal`) bridging `towerRunModel` directly to `idealTowerRun`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`, zero bare `linarith`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators ENNReal
open MeasureTheory OracleComp SampleableType
open Submission.Klein Submission.Math.GaussianPoisson Submission.Math.TowerDistortion

namespace GoodTowerData

variable {cfg : TowerConfig} {sb : Nat} {isShort : (Fin cfg.m → Int) → Bool}
variable (G : GoodTowerData cfg sb isShort)

-- =====================================================================
-- Section 3: Product-State Invariant & Ideal Tower Bounds (`uf3`, `uf2`, `badStore`, `miss`)
-- =====================================================================

/-- Support + `DensityRatioBound` predicate for a full-lattice distribution on `M_l`. -/
def IsGoodLvlDist (l : ℕ) (Kval : ℝ) (p : PMF (Fin cfg.m → ℤ)) : Prop :=
  (∀ w, p w ≠ 0 → cfg.lvlMem (l + 1) w) ∧
  DensityRatioBound
    (fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} => pmfR p w.val)
    (fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} => gaussianRho (G.s l) (G.emb w.val) / G.Z l)
    Kval

/-- Support + `DensityRatioBound` predicate for a coset-conditioned distribution on `C_{l, c}`. -/
def IsGoodCosetDist (l : ℕ) (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f)
    (c : Fin (2 ^ (cfg.desc l).a)) (Kval : ℝ) (p : PMF (Fin cfg.m → ℤ)) : Prop :=
  (∀ w, p w ≠ 0 → cfg.lvlMem (l + 1) w ∧ towerCoset cfg l w = c.val) ∧
  DensityRatioBound
    (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
      pmfR p (fun j => G.rep l hl1 hlL c j + 2 * u.val j))
    (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
      gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j)) /
        (∑' v : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
          gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * v.val j))))
    Kval

/-- Upper 1-slot (`3 ≤ l ≤ L_f`) product-state skeleton (1-FIFO: Level 3 is 1-slot!). -/
structure HiSkel (cfg : TowerConfig) where
  occ : ∀ l, 3 ≤ l → l ≤ cfg.L_f → Fin (2 ^ (cfg.desc l).a) → Bool
  ds  : ∀ l, 3 ≤ l → l ≤ cfg.L_f → Fin (2 ^ (cfg.desc l).a) → PMF (Fin cfg.m → ℤ)

def hiSkelValid (S : HiSkel cfg) : Prop :=
  ∀ l (hl3 : 3 ≤ l) (hlL : l ≤ cfg.L_f) (c : Fin (2 ^ (cfg.desc l).a)),
    S.occ l hl3 hlL c = true → G.IsGoodCosetDist l (by omega) hlL c (G.K l) (S.ds l hl3 hlL c)

/-- Exact product `PMF` over one 1-slot level `l` (`3 ≤ l ≤ L_f`). -/
noncomputable def HiSkel.lvlPMF (S : HiSkel cfg) (l : ℕ) (hl3 : 3 ≤ l) (hlL : l ≤ cfg.L_f) :
    PMF (Fin (2 ^ (cfg.desc l).a) → Option (Fin cfg.m → ℤ)) :=
  piPMF fun c => if S.occ l hl3 hlL c then (S.ds l hl3 hlL c).map some else PMF.pure none

/-- Build a `TowerArenaState` from upper 1-slot tables (`3..L_f`), FIFO-2 table, and concrete `os1`. -/
noncomputable def buildHiArena (S : HiSkel cfg)
    (f2 : Nat → List (Fin cfg.m → ℤ)) (os1 : Nat → Option (Fin cfg.m → ℤ)) :
    (l : ℕ) → TowerArenaState cfg.m → PMF (TowerArenaState cfg.m)
  | 0, ar => PMF.pure ar
  | k + 1, ar =>
    let l := cfg.L_f - k
    if hl : 3 ≤ l ∧ l ≤ cfg.L_f then
      (S.lvlPMF l hl.1 hl.2).bind fun tbl =>
        let ar' : TowerArenaState cfg.m :=
          ⟨fun l' c' => if l' = l then (if hc : c' < 2 ^ (cfg.desc l).a then tbl ⟨c', hc⟩ else none)
                        else ar.oneSlot l' c', ar.fifo⟩
        buildHiArena S f2 os1 k ar'
    else
      buildHiArena S f2 os1 k ar

/-- Upper 1-slot product arena `PMF` (`oneSlot 3..L_f` independent; `fifo 2, oneSlot 1` fixed). -/
noncomputable def hiArenaPMF (S : HiSkel cfg)
    (f2 : Nat → List (Fin cfg.m → ℤ)) (os1 : Nat → Option (Fin cfg.m → ℤ)) :
    PMF (TowerArenaState cfg.m) :=
  buildHiArena S f2 os1 (cfg.L_f + 1 - 3)
    ⟨fun l c => if l = 1 then os1 c else none,
     fun l c => if l = 2 then f2 c else []⟩

/-- Full 1-FIFO product-state skeleton covering `oneSlot 3..L_f`, `fifo 2`, and concrete `oneSlot 1`. -/
structure FullSkel (cfg : TowerConfig) where
  hi  : HiSkel cfg
  qs2 : Fin (2 ^ (cfg.desc 2).a) → List (PMF (Fin cfg.m → ℤ))
  os1 : Nat → Option (Fin cfg.m → ℤ)

def fullSkelValid (S : FullSkel cfg) : Prop :=
  G.hiSkelValid S.hi ∧
  (∀ c : Fin (2 ^ (cfg.desc 2).a), (S.qs2 c).length ≤ cfg.fifoCap ∧
    ∀ p ∈ S.qs2 c, G.IsGoodCosetDist 2 (by decide) (by have := G.hValid.hLf4; omega) c (G.K 2) p) ∧
  (∀ c w, S.os1 c = some w → c < 2 ^ (cfg.desc 1).a ∧ cfg.lvlMem 2 w ∧ towerCoset cfg 1 w = c)

/-- Full independent product `PMF` over `oneSlot 3..L_f` and `fifo 2` with concrete `oneSlot 1`. -/
noncomputable def fullArenaPMF (S : FullSkel cfg) : PMF (TowerArenaState cfg.m) :=
  (piPMF fun c : Fin (2 ^ (cfg.desc 2).a) => listPMF (S.qs2 c)).bind fun f2 =>
    hiArenaPMF S.hi
      (fun c => if hc : c < 2 ^ (cfg.desc 2).a then f2 ⟨c, hc⟩ else [])
      S.os1

/-- Combine two independent distributions on `C_{l, c}` by `(w1 + w2) / 2`. -/
noncomputable def combPMF (p1 p2 : PMF (Fin cfg.m → ℤ)) : PMF (Fin cfg.m → ℤ) :=
  p1.bind fun w1 => p2.map fun w2 j => (w1 j + w2 j) / 2

/-- Positivity of coset mass for any `IsGoodLvlDist`. -/
theorem condCoset_tsum_pos {l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) {Kval : ℝ}
    {p : PMF (Fin cfg.m → ℤ)} (hp : G.IsGoodLvlDist l Kval p) (c : Fin (2 ^ (cfg.desc l).a)) :
    0 < ∑' w : Fin cfg.m → ℤ, if towerCoset cfg l w = c.val then pmfR p w else 0 := by
  obtain ⟨a, _, ha, _, _, hpt⟩ := hp.2
  let w0 : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} := ⟨G.rep l hl1 hlL c, G.hrep_mem l hl1 hlL c⟩
  have hpos0 : 0 < pmfR p w0.val :=
    lt_of_lt_of_le (mul_pos ha (div_pos (gaussianRho_pos _ _) (G.hZ_pos l (by omega)))) (hpt w0).1
  have hsum : Summable (fun w : Fin cfg.m → ℤ => if towerCoset cfg l w = c.val then pmfR p w else 0) :=
    (pmfR_summable p).of_nonneg_of_le (fun w => by split_ifs <;> [exact pmfR_nonneg p w; exact le_rfl])
      (fun w => by split_ifs <;> [exact le_rfl; exact pmfR_nonneg p w])
  have hterm := hsum.le_tsum w0.val (fun w _ => by split_ifs <;> [exact pmfR_nonneg p w; exact le_rfl])
  dsimp only [w0] at hterm; simp only [G.hrep_cos l hl1 hlL c, ↓reduceIte] at hterm
  exact lt_of_lt_of_le hpos0 hterm

/-- Every `IsGoodLvlDist` conditioned on a positive-mass coset `c` is `IsGoodCosetDist` with the SAME `K`! -/
theorem condCoset_isGood {l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) {Kval : ℝ}
    {p : PMF (Fin cfg.m → ℤ)} (hp : G.IsGoodLvlDist l Kval p) (c : Fin (2 ^ (cfg.desc l).a)) :
    0 < (∑' w : Fin cfg.m → ℤ, if towerCoset cfg l w = c.val then pmfR p w else 0) ∧
    G.IsGoodCosetDist l hl1 hlL c Kval (condCosetPMF cfg l c.val p (G.condCoset_tsum_pos hl1 hlL hp c)) := by
  set Zp := ∑' w : Fin cfg.m → ℤ, if towerCoset cfg l w = c.val then pmfR p w else 0
  obtain ⟨a, b, ha, hab, hKb, hpt⟩ := hp.2
  have hZp_pos : 0 < Zp := G.condCoset_tsum_pos hl1 hlL hp c
  refine ⟨hZp_pos, ?_, ?_⟩
  · intro w hw
    have hpos : 0 < (if towerCoset cfg l w = c.val then pmfR p w else 0) / Zp := by
      by_contra hle; push Not at hle
      have h0 : condCosetPMF cfg l c.val p hZp_pos w = 0 := by
        change ENNReal.ofReal ((if towerCoset cfg l w = c.val then pmfR p w else 0) / Zp) = 0
        exact ENNReal.ofReal_eq_zero.mpr hle
      exact hw h0
    by_cases hc : towerCoset cfg l w = c.val
    · simp only [hc, ↓reduceIte] at hpos
      have hpw_pos : 0 < pmfR p w := (div_pos_iff_of_pos_right hZp_pos).mp hpos
      have hpw_ne : p w ≠ 0 := fun h => by
        have : pmfR p w = 0 := by unfold pmfR; rw [h, ENNReal.toReal_zero]
        linarith only [hpw_pos, this]
      exact ⟨hp.1 w hpw_ne, hc⟩
    · simp only [hc, ↓reduceIte, zero_div] at hpos; exact absurd hpos (lt_irrefl 0)
  · set Rc := ∑' v : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
        gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * v.val j))
    have hsum_q : Summable (fun v : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
        gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * v.val j))) := by
      have hfull := (G.hZ_sum l (by omega)).summable
      let f : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} :=
        fun u => ⟨fun j => G.rep l hl1 hlL c j + 2 * u.val j, (G.hrep_shift l hl1 hlL c u).1⟩
      have hinj : Function.Injective f := fun u1 u2 heq => by
        apply Subtype.ext; funext j
        have hj : G.rep l hl1 hlL c j + 2 * u1.val j = G.rep l hl1 hlL c j + 2 * u2.val j :=
          congrFun (congrArg Subtype.val heq) j
        omega
      have hcomp := Summable.comp_injective
        (f := fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} => gaussianRho (G.s l) (G.emb w.val))
        hfull hinj
      exact hcomp
    have hRc_pos : 0 < Rc := by
      let u0 : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} :=
        ⟨G.rep l hl1 hlL c, G.hLvlMono l hl1 hlL _ (G.hrep_mem l hl1 hlL c)⟩
      exact lt_of_lt_of_le (gaussianRho_pos _ _) (hsum_q.le_tsum u0 fun _ _ => (gaussianRho_pos _ _).le)
    have hbase : DensityRatioBound
        (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} => pmfR p (fun j => G.rep l hl1 hlL c j + 2 * u.val j))
        (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
          gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j)) / G.Z l) Kval :=
      ⟨a, b, ha, hab, hKb, fun u => hpt ⟨fun j => G.rep l hl1 hlL c j + 2 * u.val j, (G.hrep_shift l hl1 hlL c u).1⟩⟩
    have hcond := hbase.cond_coset hZp_pos (div_pos hRc_pos (G.hZ_pos l (by omega)))
    have hEq1 : (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
        pmfR (condCosetPMF cfg l c.val p hZp_pos) (fun j => G.rep l hl1 hlL c j + 2 * u.val j)) =
        fun u => pmfR p (fun j => G.rep l hl1 hlL c j + 2 * u.val j) / Zp := funext fun u => by
      change (ENNReal.ofReal ((if towerCoset cfg l (fun j => G.rep l hl1 hlL c j + 2 * u.val j) = c.val then
        pmfR p (fun j => G.rep l hl1 hlL c j + 2 * u.val j) else 0) / Zp)).toReal = _
      simp only [(G.hrep_shift l hl1 hlL c u).2, ↓reduceIte,
        ENNReal.toReal_ofReal (div_nonneg (pmfR_nonneg p _) hZp_pos.le)]
    have hEq2 : (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
        (gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j)) / G.Z l) / (Rc / G.Z l)) =
        fun u => gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j)) / Rc := funext fun u =>
      div_div_div_cancel_right₀ (G.hZ_pos l (by omega)).ne' _ _
    rw [hEq1]; rwa [hEq2] at hcond

/-- Fixed-coset combination step (`3 ≤ l ≤ L_f`): combines two independent `IsGoodCosetDist` on `C_{l, c}`
into an `IsGoodLvlDist (l - 1)` with distortion `K_m^2 * (1 + efc l) / (1 - efc l)` via `fixedCoset_K_step_two`! -/
theorem combPMF_isGood {l : ℕ} (hl3 : 3 ≤ l) (hlL : l ≤ cfg.L_f) (c : Fin (2 ^ (cfg.desc l).a))
    {K_m : ℝ} {p1 p2 : PMF (Fin cfg.m → ℤ)}
    (hp1 : G.IsGoodCosetDist l (by omega) hlL c K_m p1)
    (hp2 : G.IsGoodCosetDist l (by omega) hlL c K_m p2) :
    G.IsGoodLvlDist (l - 1) (K_m ^ 2 * ((1 + G.efc l) / (1 - G.efc l))) (combPMF p1 p2) := by
  have hl1 : 1 ≤ l := by omega
  have hlm1 : l - 1 < cfg.L_f := by omega
  have hl_eq : l - 1 + 1 = l := by omega
  have hss : G.s l = Real.sqrt 2 * G.s (l - 1) := by
    have h := G.hs_step (l - 1) hlm1; rwa [hl_eq] at h
  have hrepM : cfg.lvlMem l (G.rep l hl1 hlL c) := G.hLvlMono l hl1 hlL _ (G.hrep_mem l hl1 hlL c)
  let embM : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → (Fin cfg.m → ℝ) := fun z => G.emb z.val
  let embC : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → (Fin cfg.m → ℝ) :=
    fun u => G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j)
  let pairPartner : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → {w : Fin cfg.m → ℤ // cfg.lvlMem l w} →
      {w : Fin cfg.m → ℤ // cfg.lvlMem l w} := fun z u =>
    ⟨fun j => z.val j - G.rep l hl1 hlL c j - u.val j, by
      have hz : cfg.lvlMem (l - 1 + 1) z.val := by rw [hl_eq]; exact z.property
      have hr : cfg.lvlMem (l - 1 + 1) (G.rep l hl1 hlL c) := by rw [hl_eq]; exact hrepM
      have hu : cfg.lvlMem (l - 1 + 1) u.val := by rw [hl_eq]; exact u.property
      have hsub := G.hLvlSub (l - 1) (by omega) _ u.val (G.hLvlSub (l - 1) (by omega) z.val _ hz hr) hu
      rwa [hl_eq] at hsub⟩
  have hpair : ∀ z u, embC u + embC (pairPartner z u) = (2 : ℝ) • embM z := fun z u => by
    dsimp only [embC, embM, pairPartner]
    rw [← G.hemb_add, ← G.hemb_two]
    exact congrArg G.emb (funext fun j => by ring)
  set Zc := ∑' v : {w : Fin cfg.m → ℤ // cfg.lvlMem l w}, gaussianRho (G.s l) (embC v)
  have hsum_q : ∀ z, Summable fun u => gaussianRho (G.s (l - 1)) (embC u - embM z) := fun z =>
    (G.hsmooth_fc l hl3 hlL c z).1
  have hZc_pos : 0 < Zc := by
    have hfull := (G.hZ_sum l (by omega)).summable
    let f : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} :=
      fun u => ⟨fun j => G.rep l hl1 hlL c j + 2 * u.val j, (G.hrep_shift l hl1 hlL c u).1⟩
    have hinj : Function.Injective f := fun u1 u2 heq => by
      apply Subtype.ext; funext j
      have hj : G.rep l hl1 hlL c j + 2 * u1.val j = G.rep l hl1 hlL c j + 2 * u2.val j :=
        congrFun (congrArg Subtype.val heq) j
      omega
    have hsc := Summable.comp_injective
      (f := fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} => gaussianRho (G.s l) (G.emb w.val))
      hfull hinj
    exact lt_of_lt_of_le (gaussianRho_pos _ _) (hsc.le_tsum ⟨G.rep l hl1 hlL c, hrepM⟩ fun _ _ => (gaussianRho_pos _ _).le)
  -- Support of `combPMF p1 p2` lies in `M_{l-1}`
  have hsupp : ∀ w, combPMF p1 p2 w ≠ 0 → cfg.lvlMem (l - 1 + 1) w := fun w hw => by
    unfold combPMF at hw
    rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hw
    rcases hw with ⟨w1, hw1, hw2⟩
    rw [PMF.mem_support_map_iff] at hw2; rcases hw2 with ⟨w2, hw2, rfl⟩
    have h1 := hp1.1 w1 ((PMF.mem_support_iff _ _).mp hw1)
    have h2 := hp2.1 w2 ((PMF.mem_support_iff _ _).mp hw2)
    have hphi : flagPhiBits cfg.m (cfg.flagTbl l) w1 (cfg.desc l).cShift (cfg.desc l).loBits (cfg.desc l).hiStart =
        flagPhiBits cfg.m (cfg.flagTbl l) w2 (cfg.desc l).cShift (cfg.desc l).loBits (cfg.desc l).hiStart :=
      BitVec.eq_of_toNat_eq (h1.2.trans h2.2.symm)
    rw [hl_eq]
    exact G.hValid.hLvlComb l hl1 hlL w1 w2 h1.1 h2.1 hphi
  -- Exact density formula for `combPMF p1 p2` at any `z ∈ M_{l-1}`
  have hdens : ∀ z : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
      pmfR (combPMF p1 p2) z.val =
        ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
          pmfR p1 (fun j => G.rep l hl1 hlL c j + 2 * u.val j) *
          pmfR p2 (fun j => G.rep l hl1 hlL c j + 2 * (pairPartner z u).val j) := fun z => by
    have hpmf_eq : combPMF p1 p2 z.val =
        ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
          p1 (fun j => G.rep l hl1 hlL c j + 2 * u.val j) *
          p2 (fun j => G.rep l hl1 hlL c j + 2 * (pairPartner z u).val j) := by
      classical
      unfold combPMF; rw [PMF.bind_apply]
      have hinner : ∀ w1, p1 w1 * (p2.map (fun w2 j => (w1 j + w2 j) / 2)) z.val =
          if h : cfg.lvlMem (l + 1) w1 ∧ towerCoset cfg l w1 = c.val then
            p1 w1 * p2 (fun j => 2 * z.val j - w1 j)
          else 0 := fun w1 => by
        by_cases h : cfg.lvlMem (l + 1) w1 ∧ towerCoset cfg l w1 = c.val
        · simp only [h, and_self, ↓reduceDIte, PMF.map_apply]
          have huniq : ∀ w2, z.val = (fun j => (w1 j + w2 j) / 2) →
              p2 w2 ≠ 0 → w2 = fun j => 2 * z.val j - w1 j := fun w2 heq hw2 => by
            have h2 := hp2.1 w2 hw2
            obtain ⟨u1, hu1, _⟩ := G.hcos_rep l hl1 hlL c w1 h.1 h.2
            obtain ⟨u2, hu2, _⟩ := G.hcos_rep l hl1 hlL c w2 h2.1 h2.2
            funext j; have hj := congrFun heq j; have h1j := hu1 j; have h2j := hu2 j; omega
          rw [tsum_eq_single (fun j => 2 * z.val j - w1 j)]
          · by_cases hp2z : p2 (fun j => 2 * z.val j - w1 j) = 0
            · simp only [hp2z, mul_zero, ite_self]
            · have hev : ∀ j, (w1 j + (2 * z.val j - w1 j)) / 2 = z.val j := fun j => by omega
              have hfun : z.val = (fun j => (w1 j + (2 * z.val j - w1 j)) / 2) := funext fun j => (hev j).symm
              split_ifs with heq
              · rfl
              · exact absurd hfun heq
          · intro w2 hne; split_ifs with hz
            · by_contra hp2ne; exact hne (huniq w2 hz hp2ne)
            · rfl
        · simp only [h, ↓reduceDIte]
          have hp10 : p1 w1 = 0 := by by_contra hne; exact h (hp1.1 w1 hne)
          rw [hp10, zero_mul]
      simp_rw [hinner]
      let f : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → (Fin cfg.m → ℤ) :=
        fun u j => G.rep l hl1 hlL c j + 2 * u.val j
      have hinj : Function.Injective f := fun u1 u2 heq => by
        apply Subtype.ext; funext j; have hj := congrFun heq j; dsimp only [f] at hj; omega
      rw [← tsum_subtype_eq_of_support_subset (s := Set.range f)]
      · rw [← Equiv.tsum_eq (Equiv.ofInjective f hinj)]
        refine tsum_congr fun u => ?_
        have hsh := G.hrep_shift l hl1 hlL c u
        simp only [Equiv.ofInjective_apply, f, hsh, and_self, ↓reduceDIte]
        congr 2; funext j; dsimp only [pairPartner]; ring
      · intro w1 hw1
        simp only [Function.mem_support, ne_eq] at hw1
        by_cases h : cfg.lvlMem (l + 1) w1 ∧ towerCoset cfg l w1 = c.val
        · obtain ⟨u, hu, _⟩ := G.hcos_rep l hl1 hlL c w1 h.1 h.2
          exact ⟨u, funext fun j => (hu j).symm⟩
        · simp only [h, ↓reduceDIte, not_true_eq_false] at hw1
    unfold pmfR; rw [hpmf_eq, ENNReal.tsum_toReal_eq (fun u => ENNReal.mul_ne_top (p1.apply_ne_top _) (p2.apply_ne_top _))]
    exact tsum_congr fun u => ENNReal.toReal_mul
  have hsum_p : ∀ z : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
      Summable fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
        pmfR p1 (fun j => G.rep l hl1 hlL c j + 2 * u.val j) *
        pmfR p2 (fun j => G.rep l hl1 hlL c j + 2 * (pairPartner z u).val j) := fun z => by
    have h1 := Summable.comp_injective (f := pmfR p1) (pmfR_summable p1)
      (i := fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} => fun j => G.rep l hl1 hlL c j + 2 * u.val j)
      (fun u1 u2 heq => Subtype.ext <| funext fun j => by
        have hj : G.rep l hl1 hlL c j + 2 * u1.val j = G.rep l hl1 hlL c j + 2 * u2.val j := congrFun heq j
        omega)
    exact h1.of_nonneg_of_le (fun u => mul_nonneg (pmfR_nonneg p1 _) (pmfR_nonneg p2 _))
      (fun u => mul_le_of_le_one_right (pmfR_nonneg p1 _)
        (by unfold pmfR; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact p2.coe_le_one _)))
  have hp1_dr : DensityRatioBound
      (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} => pmfR p1 (fun j => G.rep l hl1 hlL c j + 2 * u.val j))
      (fun u => gaussianRho (Real.sqrt 2 * G.s (l - 1)) (embC u) / Zc) K_m := by
    have h : DensityRatioBound
        (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} => pmfR p1 (fun j => G.rep l hl1 hlL c j + 2 * u.val j))
        (fun u => gaussianRho (G.s l) (embC u) / Zc) K_m := hp1.2
    rw [hss] at h; exact h
  have hp2_dr : DensityRatioBound
      (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} => pmfR p2 (fun j => G.rep l hl1 hlL c j + 2 * u.val j))
      (fun u => gaussianRho (Real.sqrt 2 * G.s (l - 1)) (embC u) / Zc) K_m := by
    have h : DensityRatioBound
        (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} => pmfR p2 (fun j => G.rep l hl1 hlL c j + 2 * u.val j))
        (fun u => gaussianRho (G.s l) (embC u) / Zc) K_m := hp2.2
    rw [hss] at h; exact h
  have hfc := fixedCoset_K_step_two embM embC pairPartner hpair
    (G.hs_pos (l - 1) (by omega)) hZc_pos (G.hZ_pos (l - 1) (by omega))
    (G.hVfc_pos l hl3 hlL) (G.hefc_bounds l hl3 hlL).1 (G.hefc_bounds l hl3 hlL).2
    hp1_dr hp2_dr
    (fun z => ⟨(G.hsmooth_fc l hl3 hlL c z).2.1, (G.hsmooth_fc l hl3 hlL c z).2.2⟩)
    hsum_p hsum_q
  refine ⟨hsupp, ?_⟩
  -- Cast `{w // lvlMem (l - 1 + 1) w}` to `{w // lvlMem l w}`
  obtain ⟨a, b, ha, hab, hKb, hpt⟩ := hfc
  refine ⟨a, b, ha, hab, hKb, fun z => ?_⟩
  let z' : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} :=
    ⟨z.val, Eq.mp (congrArg (fun k => cfg.lvlMem k z.val) hl_eq) z.property⟩
  have h := hpt z'
  dsimp only [embM] at h
  rwa [← hdens z'] at h


-- =====================================================================
-- Section 4: Zero-Slack Real-to-Ideal Coupling & Master Trial Theorem
-- =====================================================================

/-- Exact `min 1 x` real-projection helper (safe even when `x = ⊤`!). -/
noncomputable def clamp1 (x : ℝ≥0∞) : ℝ := (min 1 x).toReal

theorem clamp1_bounds (x : ℝ≥0∞) : 0 ≤ clamp1 x ∧ clamp1 x ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h : min (1 : ℝ≥0∞) x ≤ 1 := min_le_left _ _
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])

theorem ofReal_clamp1 (x : ℝ≥0∞) : ENNReal.ofReal (clamp1 x) = min 1 x :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left 1 x))

/-- **Zero-Slack Real-to-Ideal Sample Coupling (`real_sample_le_ideal`):**
For EVERY `qMin ≥ 5` and EVERY `[0, 1]`-valued continuation `f`, real `towerSampleModel`
is bounded pointwise in expectation by `idealSample` plus `(r.nCalls : ℝ) * 2^{-126}`! -/
theorem real_sample_le_ideal {qMin : ℕ} (hqMin : 5 ≤ qMin) :
    ∀ (lvl : ℕ), 2 ≤ lvl → ∀ (ar : TowerArenaState cfg.m) (q : ℕ)
      (f : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ),
      (∀ w ar', 0 ≤ f w ar' ∧ f w ar' ≤ 1) →
      topLintegral (towerSampleModel cfg G.hm1 lvl ar q)
        (fun r => if qMin ≤ r.2.2 then
            match r.1 with | none => 1 | some w => f w r.2.1
          else 0) ≤
      pmfExp (G.idealSample lvl ar)
        (fun r => (if 0 < r.uf2 ∨ 0 < r.badStore then (1 : ℝ) else f r.w r.ar) +
          (r.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) := by
  intro lvl hl1 ar q
  induction hpair : (cfg.L_f + 1 - lvl, q)
    using WellFounded.induction (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
    generalizing lvl ar q with
  | h pair ih =>
    intro f hf
    let _ : MeasurableSpace (Option (Fin cfg.m → ℤ) × TowerArenaState cfg.m × ℕ) := ⊤
    have : DiscreteMeasurableSpace (Option (Fin cfg.m → ℤ) × TowerArenaState cfg.m × ℕ) := ⟨fun _ => trivial⟩
    let valId : IdealRes cfg.m → ℝ := fun r =>
      (if 0 < r.uf2 ∨ 0 < r.badStore then (1 : ℝ) else f r.w r.ar) +
        (r.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ)
    have hvalId_nn : ∀ r, 0 ≤ valId r := fun r =>
      add_nonneg (by split_ifs <;> [exact zero_le_one; exact (hf _ _).1]) (by positivity)
    unfold towerSampleModel
    by_cases htop : cfg.L_f < lvl
    · simp only [htop, ↓reduceDIte]
      rw [topLintegral_bind]
      let _ : MeasurableSpace (Option (List ℤ) × ℕ) := ⊤
      have : DiscreteMeasurableSpace (Option (List ℤ) × ℕ) := ⟨fun _ => trivial⟩
      have h1 : (∫⁻ r, topLintegral (match r.1 with
            | none => pure (none, ar, r.2)
            | some ws => pure (some (fun j : Fin cfg.m => ws.getD j.val 0), ar, r.2))
            (fun r0 => if qMin ≤ r0.2.2 then match r0.1 with | none => 1 | some w => f w r0.2.1 else 0)
            ∂𝒟[kleinNDModel cfg.m cfg.M_klein cfg.params_klein cfg.topShift q]) ≤
          topLintegral (kleinNDModel cfg.m cfg.M_klein cfg.params_klein cfg.topShift q)
            (fun r => match r.1 with | none => 0 | some ws => f (fun j : Fin cfg.m => ws.getD j.val 0) ar) := by
        change (∫⁻ r, _ ∂𝒟[_]) ≤ ∫⁻ r, _ ∂𝒟[_]
        refine lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun r hr => ?_)
        rcases r with ⟨_ | ws, q1⟩
        · simp only [topLintegral_pure]
          have hlt5 := G.hKlein.kleinNDModel_none_q_lt5 cfg.topShift q (none, q1) hr rfl
          simp only [show ¬(qMin ≤ q1) by omega, ↓reduceIte, le_refl]
        · simp only [topLintegral_pure]
          split_ifs
          · exact le_rfl
          · exact ENNReal.ofReal_le_ofReal (hf _ _).1
      have h2 := G.hKlein.kleinNDModel_safeExp_le cfg.topShift q (f := fun w => f w ar)
        (fun w => (hf w ar).1) (fun w => (hf w ar).2)
      refine (h1.trans h2).trans ?_
      unfold idealSample; simp only [htop, ↓reduceDIte]
      conv_rhs => rw [pmfExp_map]
      dsimp only [pTop]
      have hadd : pmfExp (G.hKlein.fullPMF.map fun z j => z j * (2 ^ cfg.topShift : ℤ)) (fun w => f w ar) +
          ENNReal.ofReal ((2 : ℝ) ^ (-126 : ℤ)) =
          pmfExp (G.hKlein.fullPMF.map fun z j => z j * (2 ^ cfg.topShift : ℤ))
            (fun w => f w ar + (1 : ℕ) * (2 : ℝ) ^ (-126 : ℤ)) := by
        rw [← pmfExp_const (G.hKlein.fullPMF.map fun z j => z j * (2 ^ cfg.topShift : ℤ)) ((2 : ℝ) ^ (-126 : ℤ))]
        unfold pmfExp; rw [← tsum_add]; refine tsum_congr fun w => ?_
        rw [← mul_add, ← ENNReal.ofReal_add (hf w ar).1 (by positivity), Nat.cast_one, one_mul]
      rw [hadd]; refine pmfExp_mono _ fun w => ?_
      simp only [lt_self_iff_false, or_self, ↓reduceIte, le_refl]
    · by_cases h3 : 3 ≤ lvl
      · have hlL : lvl ≤ cfg.L_f := by omega
        simp only [htop, h3, ↓reduceDIte]
        -- Define `[0, 1]`-valued clamped continuation `g_eff w ar1` (independent of `q1`!)
        let contIdeal : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → PMF (IdealRes cfg.m) := fun w ar1 =>
          let c := towerCoset cfg lvl w
          match ar1.oneSlot lvl c with
          | some wOld => PMF.pure ⟨fun j => (w j + wOld j) / 2, ar1.setOneSlot lvl c none, 0, 0, 0⟩
          | none =>
            let ar2 := ar1.setOneSlot lvl c (some w)
            let bs := if towerStoreCheck cfg lvl w then 0 else 1
            if hdec : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < ar2.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) then
              (G.idealSample lvl ar2).map fun r2 => ⟨r2.w, r2.ar, r2.uf2, bs + r2.badStore, r2.nCalls⟩
            else
              PMF.pure ⟨0, ar2, 0, bs + 1, 0⟩
        let g_eff : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ := fun w ar1 =>
          clamp1 (pmfExp (contIdeal w ar1) valId)
        have hg_bds : ∀ w ar1, 0 ≤ g_eff w ar1 ∧ g_eff w ar1 ≤ 1 := fun w ar1 => clamp1_bounds _
        rw [topLintegral_bind]
        have hstep_real : (∫⁻ r1, topLintegral (match r1.1 with
              | none => pure (none, r1.2.1, r1.2.2)
              | some w =>
                let c := towerCoset cfg lvl w
                match r1.2.1.oneSlot lvl c with
                | some wOld => pure (some (fun j => (w j + wOld j) / 2), r1.2.1.setOneSlot lvl c none, r1.2.2)
                | none =>
                  if towerStoreCheck cfg lvl w then
                    if hlt : r1.2.2 < q then
                      towerSampleModel cfg G.hm1 lvl (r1.2.1.setOneSlot lvl c (some w)) r1.2.2
                    else pure (none, r1.2.1.setOneSlot lvl c (some w), r1.2.2)
                  else pure (none, r1.2.1, r1.2.2))
              (fun r => if qMin ≤ r.2.2 then match r.1 with | none => 1 | some w => f w r.2.1 else 0)
              ∂𝒟[towerSampleModel cfg G.hm1 (lvl + 1) ar q]) ≤
            topLintegral (towerSampleModel cfg G.hm1 (lvl + 1) ar q)
              (fun r1 => if qMin ≤ r1.2.2 then match r1.1 with | none => 1 | some w => g_eff w r1.2.1 else 0) := by
          change (∫⁻ r1, _ ∂𝒟[_]) ≤ ∫⁻ r1, _ ∂𝒟[_]
          refine lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun r1 hr1 => ?_)
          rcases r1 with ⟨_ | w, ar1, q1⟩
          · simp only [topLintegral_pure, le_refl]
          · dsimp only
            by_cases hq1 : qMin ≤ q1
            · simp only [hq1, ↓reduceIte]
              have hc_lt := towerCoset_lt G.hValid (by omega) hlL w
              have hocc_eq : ar1.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) = ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) := by
                have hs := towerSampleModel_oneSlot_below G.hValid G.hm1 (lvl + 1) ar q (some w, ar1, q1) hr1 lvl (Nat.lt_succ_self lvl)
                dsimp only at hs; unfold TowerArenaState.oneSlotOcc; simp_rw [hs]
              cases hos : ar1.oneSlot lvl (towerCoset cfg lvl w) with
              | some wOld =>
                simp only [topLintegral_pure, hq1, ↓reduceIte]
                dsimp only [g_eff]; rw [ofReal_clamp1]; refine le_min (ENNReal.ofReal_le_one.mpr (hf _ _).2) ?_
                dsimp only [contIdeal]; rw [hos, pmfExp_pure]; dsimp only [valId]
                simp only [lt_self_iff_false, or_self, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, le_refl]
              | none =>
                dsimp only
                set ar2 := ar1.setOneSlot lvl (towerCoset cfg lvl w) (some w)
                have hdec : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < ar2.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) := by
                  rw [oneSlotOcc_insert ar1 hc_lt hos, hocc_eq]; omega
                dsimp only [g_eff]; rw [ofReal_clamp1]
                by_cases hst : towerStoreCheck cfg lvl w = true
                · have hq1_decr := (towerSampleModel_q_decr G.hValid G.hm1 (lvl + 1) ar q (some w, ar1, q1) hr1).2 rfl
                  dsimp only at hq1_decr
                  have hlt : q1 < q := by have := G.hm1; omega
                  simp only [hst, hlt, ↓reduceIte, ↓reduceDIte]
                  refine le_min (topLintegral_le_one _ fun r => by split_ifs <;> [cases r.1 <;> [exact le_rfl; exact (hf _ _).2]; exact zero_le_one]) ?_
                  have hrec := ih (cfg.L_f + 1 - lvl, q1)
                    (by rw [← hpair]; exact Prod.Lex.right _ (show _ < _ by omega)) lvl hl1 ar2 q1 rfl f hf
                  refine hrec.trans ?_
                  dsimp only [contIdeal]; rw [hos]
                  have hdec' : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < (ar1.setOneSlot lvl (towerCoset cfg lvl w) (some w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) := hdec
                  simp only [hst, hdec', ↓reduceIte, ↓reduceDIte]; conv_rhs => rw [pmfExp_map]
                  refine pmfExp_mono _ fun r2 => by dsimp only [valId]; simp only [Nat.zero_add, le_refl]
                · simp only [hst, Bool.false_eq_true, ↓reduceIte, topLintegral_pure, hq1]
                  refine le_min (by rw [ENNReal.ofReal_one]) ?_
                  dsimp only [contIdeal]; rw [hos]
                  have hdec' : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < (ar1.setOneSlot lvl (towerCoset cfg lvl w) (some w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) := hdec
                  simp only [hst, Bool.false_eq_true, hdec', ↓reduceIte, ↓reduceDIte]; conv_rhs => rw [pmfExp_map]
                  rw [← pmfExp_const (G.idealSample lvl ar2) 1]
                  refine pmfExp_mono _ fun r2 => by
                    dsimp only [valId]
                    have hpos : 0 < 1 + r2.badStore := by omega
                    simp only [hpos, or_true, ↓reduceIte]
                    exact le_add_of_nonneg_right (by positivity)
            · simp only [hq1, ↓reduceIte, ENNReal.ofReal_zero]
              -- When `q1 < qMin`, EVERY continuation has `r.2.2 ≤ q1 < qMin`, so LHS is `0`!
              have hzero_all : ∀ c : ProbComp (Option (Fin cfg.m → ℤ) × TowerArenaState cfg.m × ℕ),
                  (∀ r ∈ support c, r.2.2 ≤ q1) →
                  topLintegral c (fun r => if qMin ≤ r.2.2 then match r.1 with | none => 1 | some w => f w r.2.1 else 0) = 0 := fun c hq => by
                change (∫⁻ r, _ ∂𝒟[c]) = 0
                refine (lintegral_congr_ae (evalDist.ae_of_forall_mem_support c _ MeasurableSet.of_discrete fun r hr => ?_)).trans lintegral_zero
                have := hq r hr; simp only [show ¬(qMin ≤ r.2.2) by omega, ↓reduceIte, ENNReal.ofReal_zero]
              cases hos : ar1.oneSlot lvl (towerCoset cfg lvl w) with
              | some wOld =>
                rw [hzero_all _ fun r hr => by rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl]
              | none =>
                dsimp only; split_ifs with hst hlt
                · rw [hzero_all _ fun r hr => (towerSampleModel_q_decr G.hValid G.hm1 lvl _ q1 r hr).1]
                · rw [hzero_all _ fun r hr => by rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl]
                · rw [hzero_all _ fun r hr => by rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl]
        have hsub := ih (cfg.L_f + 1 - (lvl + 1), q)
          (by rw [← hpair]; exact Prod.Lex.left _ _ (show _ < _ by omega)) (lvl + 1) (by omega) ar q rfl g_eff hg_bds
        refine (hstep_real.trans hsub).trans ?_
        -- Combine `idealSample (lvl + 1)` + `contIdeal` into `idealSample lvl`!
        conv_rhs => unfold idealSample; simp only [htop, h3, ↓reduceDIte]
        rw [pmfExp_bind]
        refine tsum_le_tsum fun r1 => ?_
        gcongr
        rw [ENNReal.ofReal_add (by split_ifs <;> [exact zero_le_one; exact (hg_bds _ _).1]) (by positivity)]
        have hrhs_split : pmfExp (contIdeal r1.w r1.ar) (fun r2 =>
            (if 0 < r1.uf2 + r2.uf2 ∨ 0 < r1.badStore + r2.badStore then (1 : ℝ) else f r2.w r2.ar) +
            ((r1.nCalls + r2.nCalls : ℕ) : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) =
            pmfExp (match r1.ar.oneSlot lvl (towerCoset cfg lvl r1.w) with
              | some wOld => PMF.pure ⟨fun j => (r1.w j + wOld j) / 2, r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) none, r1.uf2, r1.badStore, r1.nCalls⟩
              | none =>
                if hdec : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) then
                  (G.idealSample lvl (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w))).map fun r2 =>
                    ⟨r2.w, r2.ar, r1.uf2 + r2.uf2,
                     (r1.badStore + (if towerStoreCheck cfg lvl r1.w = true then 0 else 1)) + r2.badStore, r1.nCalls + r2.nCalls⟩
                else PMF.pure ⟨0, r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w), r1.uf2,
                     (r1.badStore + (if towerStoreCheck cfg lvl r1.w = true then 0 else 1)) + 1, r1.nCalls⟩) valId := by
          dsimp only [contIdeal]
          cases r1.ar.oneSlot lvl (towerCoset cfg lvl r1.w) with
          | some wOld => simp only [pmfExp_pure, Nat.add_zero]; rfl
          | none =>
            dsimp only
            by_cases hdec : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a)
            · simp only [hdec, ↓reduceDIte]; rw [pmfExp_map, pmfExp_map]
              refine congrArg (pmfExp _) (funext fun r2 => ?_)
              dsimp only [valId]; congr 1; simp only [Nat.add_assoc]
            · simp only [hdec, ↓reduceDIte, pmfExp_pure, Nat.add_zero]
              dsimp only [valId]; simp only [Nat.add_assoc]
        refine le_trans ?_ (le_of_eq hrhs_split)
        by_cases hbad1 : 0 < r1.uf2 ∨ 0 < r1.badStore
        · simp only [hbad1, ↓reduceIte]
          rw [← ENNReal.ofReal_add zero_le_one (by positivity),
              ← pmfExp_const (contIdeal r1.w r1.ar) (1 + (r1.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))]
          refine pmfExp_mono _ fun r2 => ?_
          have hbad12 : 0 < r1.uf2 + r2.uf2 ∨ 0 < r1.badStore + r2.badStore := by omega
          simp only [hbad12, ↓reduceIte, Nat.cast_add]
          have hnn : 0 ≤ (r2.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ) := by positivity
          linarith only [hnn]
        · simp only [hbad1, ↓reduceIte]
          have hg_le : ENNReal.ofReal (g_eff r1.w r1.ar) ≤ pmfExp (contIdeal r1.w r1.ar) valId := by
            dsimp only [g_eff]; rw [ofReal_clamp1]; exact min_le_right _ _
          refine (add_le_add hg_le le_rfl).trans ?_
          rw [← pmfExp_const (contIdeal r1.w r1.ar) ((r1.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))]
          unfold pmfExp; rw [← tsum_add]; refine tsum_le_tsum fun r2 => ?_
          rw [← mul_add, ← ENNReal.ofReal_add (hvalId_nn r2) (by positivity)]
          gcongr; dsimp only [valId]; push_cast
          have h1 : (if 0 < r2.uf2 ∨ 0 < r2.badStore then (1 : ℝ) else f r2.w r2.ar) ≤
              if 0 < r1.uf2 + r2.uf2 ∨ 0 < r1.badStore + r2.badStore then (1 : ℝ) else f r2.w r2.ar := by
            split_ifs with h1 h2
            · exact le_rfl
            · omega
            · exact (hf _ _).2
            · exact le_rfl
          linarith only [h1]
      · -- FIFO level `lvl = 2`: 3 sequential draws from `lvl + 1 = 3`!
        have hl3 : lvl < 3 := by omega
        have hlL : lvl ≤ cfg.L_f := by omega
        simp only [htop, h3, ↓reduceDIte]
        -- Helper: one real Supply step bounded by `idealSupplyOne`!
        have hsup_le : ∀ ar0 q0 (h : TowerArenaState cfg.m → ℝ), (∀ a, 0 ≤ h a ∧ h a ≤ 1) →
            topLintegral (do
              let r ← towerSampleModel cfg G.hm1 (lvl + 1) ar0 q0
              match r.1 with
              | none => pure (false, r.2.1, r.2.2)
              | some w =>
                let c := towerCoset cfg lvl w; let qL := r.2.1.fifo lvl c
                if qL.length < cfg.fifoCap then
                  if towerStoreCheck cfg lvl w then pure (true, r.2.1.setFifo lvl c (qL ++ [w]), r.2.2)
                  else pure (false, r.2.1, r.2.2)
                else pure (true, r.2.1, r.2.2))
              (fun s => if qMin ≤ s.2.2 then (if s.1 then h s.2.1 else 1) else 0) ≤
            pmfExp (G.idealSupplyOne lvl ar0)
              (fun s => (if 0 < s.uf2 ∨ 0 < s.badStore then (1 : ℝ) else h s.ar) +
                (s.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) := fun ar0 q0 h hh => by
          let hs_fn : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ := fun w ar1 =>
            let c := towerCoset cfg lvl w; let qL := ar1.fifo lvl c
            if qL.length < cfg.fifoCap then
              if towerStoreCheck cfg lvl w then h (ar1.setFifo lvl c (qL ++ [w])) else 1
            else h ar1
          have hhs : ∀ w ar1, 0 ≤ hs_fn w ar1 ∧ hs_fn w ar1 ≤ 1 := fun w ar1 => by
            dsimp only [hs_fn]; split_ifs <;> [exact hh _; exact ⟨zero_le_one, le_rfl⟩; exact hh _]
          have h1 : topLintegral (do
              let r ← towerSampleModel cfg G.hm1 (lvl + 1) ar0 q0
              match r.1 with
              | none => pure (false, r.2.1, r.2.2)
              | some w =>
                let c := towerCoset cfg lvl w; let qL := r.2.1.fifo lvl c
                if qL.length < cfg.fifoCap then
                  if towerStoreCheck cfg lvl w then pure (true, r.2.1.setFifo lvl c (qL ++ [w]), r.2.2)
                  else pure (false, r.2.1, r.2.2)
                else pure (true, r.2.1, r.2.2))
              (fun s => if qMin ≤ s.2.2 then (if s.1 then h s.2.1 else 1) else 0) =
            topLintegral (towerSampleModel cfg G.hm1 (lvl + 1) ar0 q0)
              (fun r => if qMin ≤ r.2.2 then match r.1 with | none => 1 | some w => hs_fn w r.2.1 else 0) := by
            rw [topLintegral_bind]; refine lintegral_congr fun r => ?_
            rcases r with ⟨_ | w, ar1, q1⟩
            · simp only [topLintegral_pure, Bool.false_eq_true, ↓reduceIte]
            · by_cases hq1 : qMin ≤ q1 <;> (dsimp only [hs_fn]; split_ifs with hlen hst <;> simp only [topLintegral_pure, hq1, Bool.false_eq_true, ↓reduceIte])
          rw [h1]
          have h2 := ih (cfg.L_f + 1 - (lvl + 1), q0)
            (by rw [← hpair]; exact Prod.Lex.left _ _ (show _ < _ by omega)) (lvl + 1) (by omega) ar0 q0 rfl hs_fn hhs
          refine h2.trans ?_; unfold idealSupplyOne; rw [pmfExp_map]
          refine pmfExp_mono _ fun r => ?_
          dsimp only [hs_fn]
          by_cases hlen : (r.ar.fifo lvl (towerCoset cfg lvl r.w)).length < cfg.fifoCap
          · by_cases hst : towerStoreCheck cfg lvl r.w = true
            · simp only [hlen, hst, ↓reduceIte, Nat.add_zero, le_refl]
            · have hpos : 0 < r.badStore + 1 := by omega
              simp only [hlen, hst, Bool.false_eq_true, ↓reduceIte, hpos, or_true, ite_self, le_refl]
          · simp only [hlen, ↓reduceIte, le_refl]
        -- Apply `hsup_le` twice + `ih (lvl + 1)` once for Demand!
        let demCont : TowerArenaState cfg.m → PMF (IdealRes cfg.m) := fun ar2 =>
          (G.idealSample (lvl + 1) ar2).bind fun dem =>
            let c := towerCoset cfg lvl dem.w
            match dem.ar.fifo lvl c with
            | wOld :: rest => PMF.pure ⟨fun j => (dem.w j + wOld j) / 2, dem.ar.setFifo lvl c rest, dem.uf2, dem.badStore, dem.nCalls⟩
            | [] =>
              if hl : 1 ≤ lvl ∧ c < 2 ^ (cfg.desc lvl).a then
                (G.idealCosetPMF lvl hl.1 (by omega) ⟨c, hl.2⟩).map fun wOld =>
                  ⟨fun j => (dem.w j + wOld j) / 2, dem.ar,
                   dem.uf2 + (if lvl = 2 then 1 else 0), dem.badStore, dem.nCalls⟩
              else PMF.pure ⟨0, dem.ar, dem.uf2 + 1, dem.badStore, dem.nCalls⟩
        let h_dem : TowerArenaState cfg.m → ℝ := fun ar2 => clamp1 (pmfExp (demCont ar2) valId)
        have hdem_le : ∀ ar2 q2,
            topLintegral (do
              let dem ← towerSampleModel cfg G.hm1 (lvl + 1) ar2 q2
              match dem.1 with
              | none => pure (none, dem.2.1, dem.2.2)
              | some w =>
                match dem.2.1.fifo lvl (towerCoset cfg lvl w) with
                | [] => pure (none, dem.2.1, dem.2.2)
                | wOld :: rest => pure (some (fun j => (w j + wOld j) / 2), dem.2.1.setFifo lvl (towerCoset cfg lvl w) rest, dem.2.2))
              (fun r => if qMin ≤ r.2.2 then match r.1 with | none => 1 | some w => f w r.2.1 else 0) ≤
            ENNReal.ofReal (h_dem ar2) := fun ar2 q2 => by
          dsimp only [h_dem]; rw [ofReal_clamp1]
          refine le_min (topLintegral_le_one _ fun r => by split_ifs <;> [cases r.1 <;> [exact le_rfl; exact (hf _ _).2]; exact zero_le_one]) ?_
          let fd : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ := fun w ar3 =>
            match ar3.fifo lvl (towerCoset cfg lvl w) with
            | [] => 1
            | wOld :: rest => f (fun j => (w j + wOld j) / 2) (ar3.setFifo lvl (towerCoset cfg lvl w) rest)
          have hfd : ∀ w ar3, 0 ≤ fd w ar3 ∧ fd w ar3 ≤ 1 := fun w ar3 => by
            dsimp only [fd]; cases ar3.fifo lvl (towerCoset cfg lvl w) <;> [exact ⟨zero_le_one, le_rfl⟩; exact hf _ _]
          have hrew : topLintegral (do
              let dem ← towerSampleModel cfg G.hm1 (lvl + 1) ar2 q2
              match dem.1 with
              | none => pure (none, dem.2.1, dem.2.2)
              | some w =>
                match dem.2.1.fifo lvl (towerCoset cfg lvl w) with
                | [] => pure (none, dem.2.1, dem.2.2)
                | wOld :: rest => pure (some (fun j => (w j + wOld j) / 2), dem.2.1.setFifo lvl (towerCoset cfg lvl w) rest, dem.2.2))
              (fun r => if qMin ≤ r.2.2 then match r.1 with | none => 1 | some w => f w r.2.1 else 0) =
            topLintegral (towerSampleModel cfg G.hm1 (lvl + 1) ar2 q2)
              (fun dem => if qMin ≤ dem.2.2 then match dem.1 with | none => 1 | some w => fd w dem.2.1 else 0) := by
            rw [topLintegral_bind]; refine lintegral_congr fun dem => ?_
            rcases dem with ⟨_ | w, ar3, q3⟩
            · simp only [topLintegral_pure]
            · dsimp only [fd]; cases ar3.fifo lvl (towerCoset cfg lvl w) <;> simp only [topLintegral_pure]
          rw [hrew]
          have h2 := ih (cfg.L_f + 1 - (lvl + 1), q2)
            (by rw [← hpair]; exact Prod.Lex.left _ _ (show _ < _ by omega)) (lvl + 1) (by omega) ar2 q2 rfl fd hfd
          refine h2.trans ?_; dsimp only [demCont]; rw [pmfExp_bind]
          refine tsum_le_tsum fun dem => ?_; gcongr
          dsimp only [fd]
          cases hqL : dem.ar.fifo lvl (towerCoset cfg lvl dem.w) with
          | cons wOld rest => simp only [pmfExp_pure]; exact le_rfl
          | nil =>
            dsimp only
            by_cases hl : 1 ≤ lvl ∧ towerCoset cfg lvl dem.w < 2 ^ (cfg.desc lvl).a
            · simp only [hl, and_self, ↓reduceDIte]
              rw [pmfExp_map, ← pmfExp_const (G.idealCosetPMF lvl hl.1 (by omega) ⟨towerCoset cfg lvl dem.w, hl.2⟩)]
              refine pmfExp_mono _ fun wOld => ?_
              dsimp only [valId]
              have huf : (0 < dem.uf2 + (if lvl = 2 then 1 else 0)) ∨ 0 < dem.badStore := by
                have hl2 : lvl = 2 := by omega
                subst hl2; exact Or.inl (by simp only [↓reduceIte]; omega)
              simp only [huf, ↓reduceIte, ite_self, le_refl]
            · simp only [hl, ↓reduceDIte]
              rw [pmfExp_pure]; dsimp only [valId]
              have huf : 0 < dem.uf2 + 1 := by omega
              simp only [huf, true_or, ↓reduceIte, ite_self, le_refl]
        let s2Cont : TowerArenaState cfg.m → PMF (IdealRes cfg.m) := fun ar1 =>
          (G.idealSupplyOne lvl ar1).bind fun s2 =>
            (demCont s2.ar).map fun dem =>
              ⟨dem.w, dem.ar, s2.uf2 + dem.uf2, s2.badStore + dem.badStore, s2.nCalls + dem.nCalls⟩
        let h_s2 : TowerArenaState cfg.m → ℝ := fun ar1 => clamp1 (pmfExp (s2Cont ar1) valId)
        have hstep_comb : ∀ (p1 : PMF (IdealRes cfg.m)) (k : TowerArenaState cfg.m → PMF (IdealRes cfg.m)),
            pmfExp p1 (fun s => (if 0 < s.uf2 ∨ 0 < s.badStore then (1 : ℝ) else clamp1 (pmfExp (k s.ar) valId)) +
              (s.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) ≤
            pmfExp (p1.bind fun s => (k s.ar).map fun r =>
              ⟨r.w, r.ar, s.uf2 + r.uf2, s.badStore + r.badStore, s.nCalls + r.nCalls⟩) valId := fun p1 k => by
          rw [pmfExp_bind]; refine tsum_le_tsum fun s => ?_; gcongr
          rw [pmfExp_map, ENNReal.ofReal_add (by split_ifs <;> [exact zero_le_one; exact (clamp1_bounds _).1]) (by positivity)]
          by_cases hbad : 0 < s.uf2 ∨ 0 < s.badStore
          · simp only [hbad, ↓reduceIte]
            rw [← ENNReal.ofReal_add zero_le_one (by positivity),
                ← pmfExp_const (k s.ar) (1 + (s.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))]
            refine pmfExp_mono _ fun r => ?_
            dsimp only [valId]
            have hbad2 : 0 < s.uf2 + r.uf2 ∨ 0 < s.badStore + r.badStore := by omega
            simp only [hbad2, ↓reduceIte, Nat.cast_add]
            have hnn : 0 ≤ (r.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ) := by positivity
            linarith only [hnn]
          · simp only [hbad, ↓reduceIte]
            have hc : ENNReal.ofReal (clamp1 (pmfExp (k s.ar) valId)) ≤ pmfExp (k s.ar) valId := by
              rw [ofReal_clamp1]; exact min_le_right _ _
            refine (add_le_add hc le_rfl).trans ?_
            rw [← pmfExp_const (k s.ar) ((s.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))]
            unfold pmfExp; rw [← tsum_add]; refine tsum_le_tsum fun r => ?_
            rw [← mul_add, ← ENNReal.ofReal_add (hvalId_nn r) (by positivity)]
            gcongr; dsimp only [valId]; push_cast
            have h1 : (if 0 < r.uf2 ∨ 0 < r.badStore then (1 : ℝ) else f r.w r.ar) ≤
                if 0 < s.uf2 + r.uf2 ∨ 0 < s.badStore + r.badStore then (1 : ℝ) else f r.w r.ar := by
              split_ifs <;> [exact le_rfl; omega; exact (hf _ _).2; exact le_rfl]
            linarith only [h1]
        have hs2_le : ∀ ar1 q1,
            topLintegral (do
              let s2 ← (do
                let r ← towerSampleModel cfg G.hm1 (lvl + 1) ar1 q1
                match r.1 with
                | none => pure (false, r.2.1, r.2.2)
                | some w =>
                  let c := towerCoset cfg lvl w; let qL := r.2.1.fifo lvl c
                  if qL.length < cfg.fifoCap then
                    if towerStoreCheck cfg lvl w then pure (true, r.2.1.setFifo lvl c (qL ++ [w]), r.2.2)
                    else pure (false, r.2.1, r.2.2)
                  else pure (true, r.2.1, r.2.2))
              if !s2.1 then pure (none, s2.2.1, s2.2.2)
              else do
                let dem ← towerSampleModel cfg G.hm1 (lvl + 1) s2.2.1 s2.2.2
                match dem.1 with
                | none => pure (none, dem.2.1, dem.2.2)
                | some w =>
                  match dem.2.1.fifo lvl (towerCoset cfg lvl w) with
                  | [] => pure (none, dem.2.1, dem.2.2)
                  | wOld :: rest => pure (some (fun j => (w j + wOld j) / 2), dem.2.1.setFifo lvl (towerCoset cfg lvl w) rest, dem.2.2))
              (fun r => if qMin ≤ r.2.2 then match r.1 with | none => 1 | some w => f w r.2.1 else 0) ≤
            ENNReal.ofReal (h_s2 ar1) := fun ar1 q1 => by
          dsimp only [h_s2]; rw [ofReal_clamp1]
          refine le_min (topLintegral_le_one _ fun r => by split_ifs <;> [cases r.1 <;> [exact le_rfl; exact (hf _ _).2]; exact zero_le_one]) ?_
          rw [topLintegral_bind]
          let _ : MeasurableSpace (Bool × TowerArenaState cfg.m × ℕ) := ⊤
          have : DiscreteMeasurableSpace (Bool × TowerArenaState cfg.m × ℕ) := ⟨fun _ => trivial⟩
          refine le_trans (?_ : _ ≤ topLintegral _ (fun (s2 : Bool × TowerArenaState cfg.m × ℕ) =>
            if qMin ≤ s2.2.2 then (if s2.1 then h_dem s2.2.1 else 1) else 0))
            ((hsup_le ar1 q1 h_dem fun _ => clamp1_bounds _).trans (hstep_comb _ _))
          change (∫⁻ s2, _ ∂𝒟[_]) ≤ ∫⁻ s2, _ ∂𝒟[_]
          refine lintegral_mono fun s2 => ?_
          rcases s2 with ⟨_ | _, ar2, q2⟩
          · simp only [Bool.not_false, ↓reduceIte, topLintegral_pure, Bool.false_eq_true, le_refl]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hq2 : qMin ≤ q2
            · simp only [hq2, ↓reduceIte]; exact hdem_le ar2 q2
            · simp only [hq2, ↓reduceIte, ENNReal.ofReal_zero]
              have hz : ∀ r ∈ support (do
                  let dem ← towerSampleModel cfg G.hm1 (lvl + 1) ar2 q2
                  match dem.1 with
                  | none => pure (none, dem.2.1, dem.2.2)
                  | some w =>
                    match dem.2.1.fifo lvl (towerCoset cfg lvl w) with
                    | [] => pure (none, dem.2.1, dem.2.2)
                    | wOld :: rest => pure (some (fun j => (w j + wOld j) / 2), dem.2.1.setFifo lvl (towerCoset cfg lvl w) rest, dem.2.2)),
                  r.2.2 ≤ q2 := fun r hr => by
                rw [support_bind, Set.mem_iUnion₂] at hr; rcases hr with ⟨dem, hdem, hr⟩
                have hqd := (towerSampleModel_q_decr G.hValid G.hm1 (lvl + 1) ar2 q2 dem hdem).1
                rcases dem with ⟨_ | w, ar3, q3⟩
                · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hqd
                · dsimp only at hr; cases hqL : ar3.fifo lvl (towerCoset cfg lvl w) <;>
                    (rw [hqL] at hr; dsimp only at hr; rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hqd)
              change (∫⁻ r, _ ∂𝒟[_]) ≤ 0
              rw [(lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun r hr => by
                have := hz r hr; simp only [show ¬(qMin ≤ r.2.2) by omega, ↓reduceIte, ENNReal.ofReal_zero])).trans lintegral_zero]
        rw [topLintegral_bind]
        let _ : MeasurableSpace (Bool × TowerArenaState cfg.m × ℕ) := ⊤
        have : DiscreteMeasurableSpace (Bool × TowerArenaState cfg.m × ℕ) := ⟨fun _ => trivial⟩
        let realSup1 : ProbComp (Bool × TowerArenaState cfg.m × ℕ) := do
          let r ← towerSampleModel cfg G.hm1 (lvl + 1) ar q
          match r.1 with
          | none => pure (false, r.2.1, r.2.2)
          | some w =>
            let c := towerCoset cfg lvl w; let qL := r.2.1.fifo lvl c
            if qL.length < cfg.fifoCap then
              if towerStoreCheck cfg lvl w then pure (true, r.2.1.setFifo lvl c (qL ++ [w]), r.2.2)
              else pure (false, r.2.1, r.2.2)
            else pure (true, r.2.1, r.2.2)
        have hstep1 : (∫⁻ s1, topLintegral
            (if !s1.1 then pure (none, s1.2.1, s1.2.2)
            else do
              let s2 ← (do
                let r ← towerSampleModel cfg G.hm1 (lvl + 1) s1.2.1 s1.2.2
                match r.1 with
                | none => pure (false, r.2.1, r.2.2)
                | some w =>
                  if (r.2.1.fifo lvl (towerCoset cfg lvl w)).length < cfg.fifoCap then
                    if towerStoreCheck cfg lvl w then pure (true, r.2.1.setFifo lvl (towerCoset cfg lvl w) (r.2.1.fifo lvl (towerCoset cfg lvl w) ++ [w]), r.2.2)
                    else pure (false, r.2.1, r.2.2)
                  else pure (true, r.2.1, r.2.2))
              if !s2.1 then pure (none, s2.2.1, s2.2.2)
              else do
                let dem ← towerSampleModel cfg G.hm1 (lvl + 1) s2.2.1 s2.2.2
                match dem.1 with
                | none => pure (none, dem.2.1, dem.2.2)
                | some w =>
                  match dem.2.1.fifo lvl (towerCoset cfg lvl w) with
                  | [] => pure (none, dem.2.1, dem.2.2)
                  | wOld :: rest => pure (some (fun j => (w j + wOld j) / 2), dem.2.1.setFifo lvl (towerCoset cfg lvl w) rest, dem.2.2))
            (fun r => if qMin ≤ r.2.2 then match r.1 with | none => 1 | some w => f w r.2.1 else 0) ∂𝒟[realSup1]) ≤
          topLintegral realSup1 (fun (s1 : Bool × TowerArenaState cfg.m × ℕ) =>
            if qMin ≤ s1.2.2 then (if s1.1 then h_s2 s1.2.1 else 1) else 0) := by
          change (∫⁻ s1, _ ∂𝒟[_]) ≤ ∫⁻ s1, _ ∂𝒟[_]
          refine lintegral_mono fun s1 => ?_
          rcases s1 with ⟨_ | _, ar1, q1⟩
          · simp only [Bool.not_false, ↓reduceIte, topLintegral_pure, Bool.false_eq_true, le_refl]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hq1 : qMin ≤ q1
            · simp only [hq1, ↓reduceIte]; exact hs2_le ar1 q1
            · simp only [hq1, ↓reduceIte, ENNReal.ofReal_zero]
              have hz : ∀ r ∈ support (do
                  let s2 ← (do
                    let r ← towerSampleModel cfg G.hm1 (lvl + 1) ar1 q1
                    match r.1 with
                    | none => pure (false, r.2.1, r.2.2)
                    | some w =>
                      if (r.2.1.fifo lvl (towerCoset cfg lvl w)).length < cfg.fifoCap then
                        if towerStoreCheck cfg lvl w then pure (true, r.2.1.setFifo lvl (towerCoset cfg lvl w) (r.2.1.fifo lvl (towerCoset cfg lvl w) ++ [w]), r.2.2)
                        else pure (false, r.2.1, r.2.2)
                      else pure (true, r.2.1, r.2.2))
                  if !s2.1 then pure (none, s2.2.1, s2.2.2)
                  else do
                    let dem ← towerSampleModel cfg G.hm1 (lvl + 1) s2.2.1 s2.2.2
                    match dem.1 with
                    | none => pure (none, dem.2.1, dem.2.2)
                    | some w =>
                      match dem.2.1.fifo lvl (towerCoset cfg lvl w) with
                      | [] => pure (none, dem.2.1, dem.2.2)
                      | wOld :: rest => pure (some (fun j => (w j + wOld j) / 2), dem.2.1.setFifo lvl (towerCoset cfg lvl w) rest, dem.2.2)),
                  r.2.2 ≤ q1 := fun r hr => by
                rw [support_bind, Set.mem_iUnion₂] at hr; rcases hr with ⟨s2, hs2, hr⟩
                rw [support_bind, Set.mem_iUnion₂] at hs2; rcases hs2 with ⟨r2, hr2, hs2⟩
                have hq2 := (towerSampleModel_q_decr G.hValid G.hm1 (lvl + 1) ar1 q1 r2 hr2).1
                have hs2q : s2.2.2 ≤ q1 := by
                  rcases r2 with ⟨_ | w, ar2, q2⟩
                  · rw [support_pure, Set.mem_singleton_iff] at hs2; subst hs2; exact hq2
                  · dsimp only at hs2; split_ifs at hs2 <;> (rw [support_pure, Set.mem_singleton_iff] at hs2; subst hs2; exact hq2)
                by_cases hb2 : s2.1 = true
                · simp only [hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, support_bind, Set.mem_iUnion₂] at hr
                  rcases hr with ⟨dem, hdem, hr⟩
                  have hqd := (towerSampleModel_q_decr G.hValid G.hm1 (lvl + 1) s2.2.1 s2.2.2 dem hdem).1
                  rcases dem with ⟨_ | w, ar3, q3⟩
                  · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hqd.trans hs2q
                  · dsimp only at hr; cases hqL : ar3.fifo lvl (towerCoset cfg lvl w) <;>
                      (rw [hqL] at hr; dsimp only at hr; rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hqd.trans hs2q)
                · simp only [hb2, Bool.not_false, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr
                  subst hr; exact hs2q
              change (∫⁻ r, _ ∂𝒟[_]) ≤ 0
              rw [(lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun r hr => by
                have := hz r hr; simp only [show ¬(qMin ≤ r.2.2) by omega, ↓reduceIte, ENNReal.ofReal_zero])).trans lintegral_zero]
        refine ((hstep1.trans (hsup_le ar q h_s2 fun _ => clamp1_bounds _)).trans (hstep_comb _ _)).trans (le_of_eq ?_)
        congr 1; conv_rhs => unfold idealSample; simp only [htop, h3, ↓reduceDIte]
        change ((G.idealSupplyOne lvl ar).bind fun s1 => (s2Cont s1.ar).map _) =
               ((G.idealSupplyOne lvl ar).bind fun s1 => (G.idealSupplyOne lvl s1.ar).bind fun s2 => _)
        refine congrArg (PMF.bind (G.idealSupplyOne lvl ar)) (funext fun s1 => ?_)
        dsimp only [s2Cont]
        rw [PMF.map_bind]
        refine congrArg (PMF.bind (G.idealSupplyOne lvl s1.ar)) (funext fun s2 => ?_)
        dsimp only [demCont]
        rw [PMF.map_comp, PMF.map_bind]
        refine congrArg (PMF.bind (G.idealSample (lvl + 1) s2.ar)) (funext fun dem => ?_)
        cases dem.ar.fifo lvl (towerCoset cfg lvl dem.w) with
        | cons wOld rest =>
          rw [PMF.pure_map]; dsimp only [Function.comp_def]; simp only [Nat.add_assoc]
        | nil =>
          dsimp only
          by_cases hl : 1 ≤ lvl ∧ towerCoset cfg lvl dem.w < 2 ^ (cfg.desc lvl).a
          · simp only [hl, and_self, ↓reduceDIte]
            rw [PMF.map_comp]; congr 1; funext wOld; dsimp only [Function.comp_def]; simp only [Nat.add_assoc]
          · simp only [hl, ↓reduceDIte]
            rw [PMF.pure_map]; dsimp only [Function.comp_def]; simp only [Nat.add_assoc]

private theorem towerWarmupModel_q_decr (lvl cnt : ℕ) (ar : TowerArenaState cfg.m) (qt : ℕ)
    (r : Bool × TowerArenaState cfg.m × ℕ) (hr : r ∈ support (towerWarmupModel cfg G.hm1 lvl cnt ar qt)) :
    r.2.2 ≤ qt := by
  induction cnt generalizing ar qt with
  | zero => rw [towerWarmupModel, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl
  | succ cnt ih =>
    unfold towerWarmupModel at hr; rw [support_bind, Set.mem_iUnion₂] at hr
    rcases hr with ⟨s, hs, hr⟩; unfold towerSupplyOneModel at hs; rw [support_bind, Set.mem_iUnion₂] at hs
    rcases hs with ⟨r0, hr0, hs⟩; have hq0 := (towerSampleModel_q_decr G.hValid G.hm1 (lvl + 1) ar qt r0 hr0).1
    have hsq : s.2.2 ≤ qt := by
      rcases r0 with ⟨_ | w, a0, q0⟩
      · rw [support_pure, Set.mem_singleton_iff] at hs; subst hs; exact hq0
      · dsimp only at hs; split_ifs at hs <;> (rw [support_pure, Set.mem_singleton_iff] at hs; subst hs; exact hq0)
    split_ifs at hr
    · exact (ih _ s.2.2 hr).trans hsq
    · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hsq

private theorem towerLvl1LoopModel_q_decr (n : ℕ) (ar : TowerArenaState cfg.m) (qt : ℕ)
    (r : ℕ × Option (Fin cfg.m → ℤ) × TowerArenaState cfg.m × ℕ)
    (hr : r ∈ support (towerLvl1LoopModel cfg G.hm1 isShort n ar qt)) : r.2.2.2 ≤ qt := by
  induction n generalizing ar qt with
  | zero => rw [towerLvl1LoopModel, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl
  | succ n ih =>
    unfold towerLvl1LoopModel at hr; rw [support_bind, Set.mem_iUnion₂] at hr
    rcases hr with ⟨r0, hr0, hr⟩; have hq0 := (towerSampleModel_q_decr G.hValid G.hm1 2 ar qt r0 hr0).1
    rcases r0 with ⟨_ | w0, a0, q0⟩
    · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hq0
    · dsimp only at hr; cases hos0 : a0.oneSlot 1 (towerCoset cfg 1 w0) with
      | none =>
        rw [hos0] at hr; dsimp only at hr; split_ifs at hr
        · exact (ih _ q0 hr).trans hq0
        · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hq0
      | some wO =>
        rw [hos0] at hr; dsimp only at hr; split_ifs at hr
        · rw [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hq0
        · exact (ih _ q0 hr).trans hq0

/-- Real-to-ideal coupling for 1-FIFO `towerRunModel` (combining `warmup 2` + `lvl1Loop`; `warm3 = 0`). -/
theorem real_towerRun_le_ideal {B Q : ℕ} (hBQ : B + 5 ≤ Q) :
    Pr{let r ← towerRunModel cfg G.hm1 isShort (TowerArenaState.empty cfg.m) Q}[r.1 ≠ 1] ≤
      Pr{let r ← towerRunModel cfg G.hm1 isShort (TowerArenaState.empty cfg.m) Q}[B < Q - r.2.2.2] +
      pmfExp (G.idealTowerRun (TowerArenaState.empty cfg.m))
        (fun r => (if r.hit = false ∨ 0 < r.uf2 ∨ 0 < r.badStore then (1 : ℝ) else 0) +
          (r.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) := by
  set qMin : ℕ := Q - B
  have hqMin5 : 5 ≤ qMin := by omega
  let _ : MeasurableSpace (ℕ × Option (Fin cfg.m → ℤ) × TowerArenaState cfg.m × ℕ) := ⊤
  have : DiscreteMeasurableSpace (ℕ × Option (Fin cfg.m → ℤ) × TowerArenaState cfg.m × ℕ) := ⟨fun _ => trivial⟩
  have hsplit : Pr{let r ← towerRunModel cfg G.hm1 isShort (TowerArenaState.empty cfg.m) Q}[r.1 ≠ 1] ≤
      Pr{let r ← towerRunModel cfg G.hm1 isShort (TowerArenaState.empty cfg.m) Q}[B < Q - r.2.2.2] +
      topLintegral (towerRunModel cfg G.hm1 isShort (TowerArenaState.empty cfg.m) Q)
        (fun r => if qMin ≤ r.2.2.2 ∧ r.1 ≠ 1 then (1 : ℝ) else 0) := by
    rw [prEvent_eq_topLintegral, prEvent_eq_topLintegral]
    refine (lintegral_mono fun r => ENNReal.ofReal_le_ofReal ?_).trans (topLintegral_add_le _ _ _)
    by_cases hgt : B < Q - r.2.2.2
    · simp only [hgt, ↓reduceIte]; split_ifs <;> linarith only []
    · have hge : qMin ≤ r.2.2.2 := by dsimp only [qMin]; omega
      simp only [hgt, hge, true_and, ↓reduceIte, zero_add, le_refl]
  refine hsplit.trans (add_le_add le_rfl ?_)
  let valRun : IdealRunRes cfg.m → ℝ := fun r =>
    (if r.hit = false ∨ 0 < r.uf2 ∨ 0 < r.badStore then (1 : ℝ) else 0) +
      (r.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ)
  have hvalRun_nn : ∀ r, 0 ≤ valRun r := fun r =>
    add_nonneg (by split_ifs <;> [exact zero_le_one; exact le_rfl]) (by positivity)
  -- Step 1: `towerLvl1LoopModel` ≤ `idealLvl1Loop`
  have hlvl1_le : ∀ n ar q,
      topLintegral (towerLvl1LoopModel cfg G.hm1 isShort n ar q)
        (fun r => if qMin ≤ r.2.2.2 ∧ r.1 ≠ 1 then (1 : ℝ) else 0) ≤
      pmfExp (G.idealLvl1Loop n ar) valRun := by
    intro n; induction n with
    | zero =>
      intro ar q; unfold towerLvl1LoopModel idealLvl1Loop
      rw [topLintegral_pure, pmfExp_pure]; dsimp only [valRun]
      simp only [true_or, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
      split_ifs <;> [exact le_rfl; exact ENNReal.ofReal_le_ofReal zero_le_one]
    | succ n ih =>
      intro ar q; unfold towerLvl1LoopModel
      let f1 : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ := fun w ar1 =>
        let c := towerCoset cfg 1 w
        match ar1.oneSlot 1 c with
        | none =>
          if towerStoreCheck cfg 1 w then clamp1 (pmfExp (G.idealLvl1Loop n (ar1.setOneSlot 1 c (some w))) valRun)
          else 1
        | some wOld =>
          if isShort (fun j => (w j + wOld j) / 2) then 0
          else clamp1 (pmfExp (G.idealLvl1Loop n (ar1.setOneSlot 1 c none)) valRun)
      have hf1 : ∀ w ar1, 0 ≤ f1 w ar1 ∧ f1 w ar1 ≤ 1 := fun w ar1 => by
        dsimp only [f1]; cases ar1.oneSlot 1 (towerCoset cfg 1 w) with
        | none => dsimp only; split_ifs <;> [exact clamp1_bounds _; exact ⟨zero_le_one, le_rfl⟩]
        | some _ => dsimp only; split_ifs <;> [exact ⟨le_rfl, zero_le_one⟩; exact clamp1_bounds _]
      rw [topLintegral_bind]
      let _ : MeasurableSpace (Option (Fin cfg.m → ℤ) × TowerArenaState cfg.m × ℕ) := ⊤
      have : DiscreteMeasurableSpace (Option (Fin cfg.m → ℤ) × TowerArenaState cfg.m × ℕ) := ⟨fun _ => trivial⟩
      refine le_trans (?_ : _ ≤ topLintegral (towerSampleModel cfg G.hm1 2 ar q)
        (fun r1 => if qMin ≤ r1.2.2 then match r1.1 with | none => 1 | some w => f1 w r1.2.1 else 0))
        ((G.real_sample_le_ideal hqMin5 2 (by decide) ar q f1 hf1).trans ?_)
      · change (∫⁻ r1, _ ∂𝒟[_]) ≤ ∫⁻ r1, _ ∂𝒟[_]
        refine lintegral_mono fun r1 => ?_
        rcases r1 with ⟨_ | w, ar1, q1⟩
        · simp only [topLintegral_pure, ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, and_true, le_refl]
        · dsimp only
          by_cases hq1 : qMin ≤ q1
          · simp only [hq1, ↓reduceIte]; dsimp only [f1]
            cases hos : ar1.oneSlot 1 (towerCoset cfg 1 w) with
            | none =>
              dsimp only; split_ifs with hst
              · rw [ofReal_clamp1]
                exact le_min (topLintegral_le_one _ fun r => by split_ifs <;> [exact le_rfl; exact zero_le_one])
                  (ih _ q1)
              · simp only [topLintegral_pure, hq1, ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, and_self, ↓reduceIte, le_refl]
            | some wOld =>
              dsimp only; split_ifs with hsh
              · simp only [topLintegral_pure, ne_eq, not_true_eq_false, and_false, ↓reduceIte, le_refl]
              · rw [ofReal_clamp1]
                exact le_min (topLintegral_le_one _ fun r => by split_ifs <;> [exact le_rfl; exact zero_le_one])
                  (ih _ q1)
          · simp only [hq1, ↓reduceIte, ENNReal.ofReal_zero]
            cases hos : ar1.oneSlot 1 (towerCoset cfg 1 w) with
            | none =>
              dsimp only; split_ifs
              · change (∫⁻ r, _ ∂𝒟[_]) ≤ 0
                rw [(lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun r hr => by
                  have := G.towerLvl1LoopModel_q_decr n _ q1 r hr; simp only [show ¬(qMin ≤ r.2.2.2) by omega, false_and, ↓reduceIte, ENNReal.ofReal_zero])).trans lintegral_zero]
              · simp only [topLintegral_pure, hq1, false_and, ↓reduceIte, ENNReal.ofReal_zero, le_refl]
            | some wOld =>
              dsimp only; split_ifs
              · simp only [topLintegral_pure, ne_eq, not_true_eq_false, and_false, ↓reduceIte, ENNReal.ofReal_zero, le_refl]
              · change (∫⁻ r, _ ∂𝒟[_]) ≤ 0
                rw [(lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun r hr => by
                  have := G.towerLvl1LoopModel_q_decr n _ q1 r hr; simp only [show ¬(qMin ≤ r.2.2.2) by omega, false_and, ↓reduceIte, ENNReal.ofReal_zero])).trans lintegral_zero]
      unfold idealLvl1Loop; rw [pmfExp_bind]
      refine tsum_le_tsum fun r1 => ?_; gcongr
      rw [ENNReal.ofReal_add (by split_ifs <;> [exact zero_le_one; exact (hf1 _ _).1]) (by positivity)]
      dsimp only [f1]
      cases r1.ar.oneSlot 1 (towerCoset cfg 1 r1.w) with
      | none =>
        rw [pmfExp_map]
        by_cases hbad1 : 0 < r1.uf2 ∨ 0 < r1.badStore
        · simp only [hbad1, ↓reduceIte]
          rw [← ENNReal.ofReal_add zero_le_one (by positivity),
              ← pmfExp_const (G.idealLvl1Loop n _) (1 + (r1.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))]
          refine pmfExp_mono _ fun r2 => ?_
          dsimp only [valRun]
          have hbad12 : r2.hit = false ∨ 0 < r1.uf2 + r2.uf2 ∨
              0 < r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore := by omega
          simp only [hbad12, ↓reduceIte, Nat.cast_add]
          have hnn : 0 ≤ (r2.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ) := by positivity
          linarith only [hnn]
        · simp only [hbad1, ↓reduceIte]
          by_cases hst : towerStoreCheck cfg 1 r1.w = true
          · simp only [hst, ↓reduceIte, Nat.add_zero]
            let aNext := r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)
            have hc : ENNReal.ofReal (clamp1 (pmfExp (G.idealLvl1Loop n aNext) valRun)) ≤ pmfExp (G.idealLvl1Loop n aNext) valRun := by
              rw [ofReal_clamp1]; exact min_le_right _ _
            refine (add_le_add hc le_rfl).trans ?_
            rw [← pmfExp_const (G.idealLvl1Loop n aNext) ((r1.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))]
            unfold pmfExp; rw [← tsum_add]; refine tsum_le_tsum fun r2 => ?_
            rw [← mul_add, ← ENNReal.ofReal_add (hvalRun_nn r2) (by positivity)]
            gcongr; dsimp only [valRun]; push_cast
            have hle : (if r2.hit = false ∨ 0 < r2.uf2 ∨ 0 < r2.badStore then (1 : ℝ) else 0) ≤
                if r2.hit = false ∨ 0 < r1.uf2 + r2.uf2 ∨ 0 < r1.badStore + r2.badStore then (1 : ℝ) else 0 := by
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso; rcases h1 with h | h | h
                · exact h2 (Or.inl h)
                · exact h2 (Or.inr (Or.inl (by omega)))
                · exact h2 (Or.inr (Or.inr (by omega)))
              · exact zero_le_one
              · exact le_rfl
            linarith only [hle]
          · simp only [hst, Bool.false_eq_true, ↓reduceIte]
            rw [← ENNReal.ofReal_add zero_le_one (by positivity),
                ← pmfExp_const (G.idealLvl1Loop n _) (1 + (r1.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))]
            refine pmfExp_mono _ fun r2 => ?_
            dsimp only [valRun]
            have hpos : 0 < r1.badStore + 1 + r2.badStore := by omega
            simp only [hpos, or_true, ↓reduceIte, Nat.cast_add]
            have hnn : 0 ≤ (r2.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ) := by positivity
            linarith only [hnn]
      | some wOld =>
        by_cases hsh : isShort (fun j => (r1.w j + wOld j) / 2) = true
        · simp only [hsh, ↓reduceIte, pmfExp_pure]; dsimp only [valRun]
          rw [← ENNReal.ofReal_add (by split_ifs <;> [exact zero_le_one; exact le_rfl]) (by positivity)]
          gcongr; simp only [Bool.true_eq_false, false_or, le_refl]
        · simp only [hsh, Bool.false_eq_true, ↓reduceIte]; rw [pmfExp_map]
          by_cases hbad1 : 0 < r1.uf2 ∨ 0 < r1.badStore
          · simp only [hbad1, ↓reduceIte]
            rw [← ENNReal.ofReal_add zero_le_one (by positivity),
                ← pmfExp_const (G.idealLvl1Loop n _) (1 + (r1.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))]
            refine pmfExp_mono _ fun r2 => ?_
            dsimp only [valRun]
            have hbad12 : r2.hit = false ∨ 0 < r1.uf2 + r2.uf2 ∨ 0 < r1.badStore + r2.badStore := by omega
            simp only [hbad12, ↓reduceIte, Nat.cast_add]
            have hnn : 0 ≤ (r2.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ) := by positivity
            linarith only [hnn]
          · simp only [hbad1, ↓reduceIte]
            let aNext := r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none
            have hc : ENNReal.ofReal (clamp1 (pmfExp (G.idealLvl1Loop n aNext) valRun)) ≤ pmfExp (G.idealLvl1Loop n aNext) valRun := by
              rw [ofReal_clamp1]; exact min_le_right _ _
            refine (add_le_add hc le_rfl).trans ?_
            rw [← pmfExp_const (G.idealLvl1Loop n aNext) ((r1.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))]
            unfold pmfExp; rw [← tsum_add]; refine tsum_le_tsum fun r2 => ?_
            rw [← mul_add, ← ENNReal.ofReal_add (hvalRun_nn r2) (by positivity)]
            gcongr; dsimp only [valRun]; push_cast
            have hle : (if r2.hit = false ∨ 0 < r2.uf2 ∨ 0 < r2.badStore then (1 : ℝ) else 0) ≤
                if r2.hit = false ∨ 0 < r1.uf2 + r2.uf2 ∨ 0 < r1.badStore + r2.badStore then (1 : ℝ) else 0 := by
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso; rcases h1 with h | h | h
                · exact h2 (Or.inl h)
                · exact h2 (Or.inr (Or.inl (by omega)))
                · exact h2 (Or.inr (Or.inr (by omega)))
              · exact zero_le_one
              · exact le_rfl
            linarith only [hle]
  -- Step 2: `towerWarmupModel` ≤ `idealWarmup` (generic in `[0, 1]`-valued `h`)
  have hwarm_le : ∀ (lvl : ℕ) (hl1 : 1 ≤ lvl) (hl3 : lvl < 3) (cnt : ℕ) (ar : TowerArenaState cfg.m) (q : ℕ)
      (h : TowerArenaState cfg.m → ℝ), (∀ a, 0 ≤ h a ∧ h a ≤ 1) →
      topLintegral (towerWarmupModel cfg G.hm1 lvl cnt ar q)
        (fun w => if qMin ≤ w.2.2 then (if w.1 then h w.2.1 else 1) else 0) ≤
      pmfExp (G.idealWarmup lvl cnt ar)
        (fun w => (if 0 < w.uf2 ∨ 0 < w.badStore then (1 : ℝ) else h w.ar) +
          (w.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) := fun lvl hl1 hl3 cnt => by
    induction cnt with
    | zero =>
      intro ar q h hh; unfold towerWarmupModel idealWarmup
      rw [topLintegral_pure, pmfExp_pure]; simp only [↓reduceIte, lt_self_iff_false, or_self, Nat.cast_zero, zero_mul, add_zero]
      split_ifs <;> [exact le_rfl; exact ENNReal.ofReal_le_ofReal (hh ar).1]
    | succ cnt ih =>
      intro ar q h hh; unfold towerWarmupModel
      let contW : TowerArenaState cfg.m → ℝ := fun a =>
        clamp1 (pmfExp (G.idealWarmup lvl cnt a)
          (fun w => (if 0 < w.uf2 ∨ 0 < w.badStore then (1 : ℝ) else h w.ar) +
            (w.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ)))
      let f_sup : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ := fun w ar1 =>
        let c := towerCoset cfg lvl w; let qL := ar1.fifo lvl c
        if qL.length < cfg.fifoCap then
          if towerStoreCheck cfg lvl w then contW (ar1.setFifo lvl c (qL ++ [w])) else 1
        else contW ar1
      have hfs : ∀ w ar1, 0 ≤ f_sup w ar1 ∧ f_sup w ar1 ≤ 1 := fun w ar1 => by
        dsimp only [f_sup]; split_ifs <;> [exact clamp1_bounds _; exact ⟨zero_le_one, le_rfl⟩; exact clamp1_bounds _]
      unfold towerSupplyOneModel; rw [bind_assoc, topLintegral_bind]
      let _ : MeasurableSpace (Bool × TowerArenaState cfg.m × ℕ) := ⊤
      have : DiscreteMeasurableSpace (Bool × TowerArenaState cfg.m × ℕ) := ⟨fun _ => trivial⟩
      let _ : MeasurableSpace (Option (Fin cfg.m → ℤ) × TowerArenaState cfg.m × ℕ) := ⊤
      have : DiscreteMeasurableSpace (Option (Fin cfg.m → ℤ) × TowerArenaState cfg.m × ℕ) := ⟨fun _ => trivial⟩
      refine le_trans (?_ : _ ≤ topLintegral (towerSampleModel cfg G.hm1 (lvl + 1) ar q)
        (fun r0 => if qMin ≤ r0.2.2 then match r0.1 with | none => 1 | some w => f_sup w r0.2.1 else 0))
        ((G.real_sample_le_ideal hqMin5 (lvl + 1) (by omega) ar q f_sup hfs).trans ?_)
      · change (∫⁻ r0, _ ∂𝒟[_]) ≤ ∫⁻ r0, _ ∂𝒟[_]
        refine lintegral_mono fun r0 => ?_
        rcases r0 with ⟨_ | w, ar1, q1⟩
        · simp only [pure_bind, Bool.false_eq_true, ↓reduceIte, topLintegral_pure, le_refl]
        · dsimp only [f_sup]
          have hstep : ∀ (a' : TowerArenaState cfg.m),
              topLintegral (towerWarmupModel cfg G.hm1 lvl cnt a' q1)
                (fun w => if qMin ≤ w.2.2 then (if w.1 then h w.2.1 else 1) else 0) ≤
              ENNReal.ofReal (if qMin ≤ q1 then contW a' else 0) := fun a' => by
            by_cases hq1 : qMin ≤ q1
            · simp only [hq1, ↓reduceIte]; dsimp only [contW]; rw [ofReal_clamp1]
              exact le_min (topLintegral_le_one _ fun w => by split_ifs <;> [exact (hh _).2; exact le_rfl; exact zero_le_one])
                (ih a' q1 h hh)
            · simp only [hq1, ↓reduceIte, ENNReal.ofReal_zero]
              change (∫⁻ w, _ ∂𝒟[_]) ≤ 0
              rw [(lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun w hw => by
                have := G.towerWarmupModel_q_decr lvl cnt a' q1 w hw; simp only [show ¬(qMin ≤ w.2.2) by omega, ↓reduceIte, ENNReal.ofReal_zero])).trans lintegral_zero]
          by_cases hlen : (ar1.fifo lvl (towerCoset cfg lvl w)).length < cfg.fifoCap
          · by_cases hst : towerStoreCheck cfg lvl w = true
            · simp only [hlen, hst, ↓reduceIte, pure_bind]; exact hstep _
            · simp only [hlen, hst, Bool.false_eq_true, ↓reduceIte, pure_bind, topLintegral_pure, le_refl]
          · simp only [hlen, ↓reduceIte, pure_bind]; exact hstep _
      unfold idealWarmup idealSupplyOne
      have hbm : ∀ {α β γ : Type} (p : PMF α) (fn : α → β) (g : β → PMF γ),
          (p.map fn).bind g = p.bind (fun a => g (fn a)) := fun p fn g => by
        rw [pmf_map_eq_bind, PMF.bind_bind]
        exact congrArg (PMF.bind p) (funext fun a => PMF.pure_bind (fn a) g)
      rw [hbm, pmfExp_bind]
      refine tsum_le_tsum fun r0 => ?_; gcongr
      rw [ENNReal.ofReal_add (by split_ifs <;> [exact zero_le_one; exact (hfs _ _).1]) (by positivity)]
      dsimp only [f_sup]
      have hcomb_w : ∀ (ar1 : TowerArenaState cfg.m) (bs : ℕ),
          ENNReal.ofReal (if 0 < r0.uf2 ∨ 0 < r0.badStore then (1 : ℝ) else if bs = 0 then contW ar1 else 1) +
            ENNReal.ofReal ((r0.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) ≤
          pmfExp (G.idealWarmup lvl cnt ar1) (fun r2 =>
            (if 0 < r0.uf2 + r2.uf2 ∨ 0 < r0.badStore + bs + r2.badStore then (1 : ℝ) else h r2.ar) +
            ((r0.nCalls + r2.nCalls : ℕ) : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) := fun ar1 bs => by
        by_cases hbad : 0 < r0.uf2 ∨ 0 < r0.badStore ∨ bs ≠ 0
        · have hite : (if 0 < r0.uf2 ∨ 0 < r0.badStore then (1 : ℝ) else if bs = 0 then contW ar1 else 1) = 1 := by
            split_ifs with h1 h2 <;> [rfl; omega; rfl]
          rw [hite, ← ENNReal.ofReal_add zero_le_one (by positivity),
              ← pmfExp_const (G.idealWarmup lvl cnt ar1) (1 + (r0.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))]
          refine pmfExp_mono _ fun r2 => ?_
          have hbad2 : 0 < r0.uf2 + r2.uf2 ∨ 0 < r0.badStore + bs + r2.badStore := by omega
          simp only [hbad2, ↓reduceIte, Nat.cast_add]
          have hnn : 0 ≤ (r2.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ) := by positivity
          linarith only [hnn]
        · push Not at hbad
          have hnot : ¬(0 < r0.uf2 ∨ 0 < r0.badStore) := by omega
          simp only [hnot, hbad.2.2, ↓reduceIte, Nat.add_zero]
          have hc : ENNReal.ofReal (contW ar1) ≤ pmfExp (G.idealWarmup lvl cnt ar1)
              (fun w => (if 0 < w.uf2 ∨ 0 < w.badStore then (1 : ℝ) else h w.ar) +
                (w.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) := by
            dsimp only [contW]; rw [ofReal_clamp1]; exact min_le_right _ _
          refine (add_le_add hc le_rfl).trans ?_
          rw [← pmfExp_const (G.idealWarmup lvl cnt ar1) ((r0.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))]
          unfold pmfExp; rw [← tsum_add]; refine tsum_le_tsum fun r2 => ?_
          rw [← mul_add, ← ENNReal.ofReal_add (add_nonneg (by split_ifs <;> [exact zero_le_one; exact (hh _).1]) (by positivity)) (by positivity)]
          gcongr; push_cast
          have hle : (if 0 < r2.uf2 ∨ 0 < r2.badStore then (1 : ℝ) else h r2.ar) ≤
              if 0 < r0.uf2 + r2.uf2 ∨ 0 < r0.badStore + r2.badStore then (1 : ℝ) else h r2.ar := by
            split_ifs <;> [exact le_rfl; omega; exact (hh _).2; exact le_rfl]
          linarith only [hle]
      by_cases hlen : (r0.ar.fifo lvl (towerCoset cfg lvl r0.w)).length < cfg.fifoCap
      · by_cases hst : towerStoreCheck cfg lvl r0.w = true
        · simp only [hlen, hst, ↓reduceIte, Nat.add_zero]
          rw [pmfExp_map]; simpa only [↓reduceIte, Nat.add_zero] using hcomb_w (r0.ar.setFifo lvl (towerCoset cfg lvl r0.w) (r0.ar.fifo lvl (towerCoset cfg lvl r0.w) ++ [r0.w])) 0
        · simp only [hlen, hst, Bool.false_eq_true, ↓reduceIte]
          rw [pmfExp_map]; simpa only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] using hcomb_w (r0.ar.setFifo lvl (towerCoset cfg lvl r0.w) (r0.ar.fifo lvl (towerCoset cfg lvl r0.w) ++ [r0.w])) 1
      · simp only [hlen, ↓reduceIte]
        rw [pmfExp_map]; simpa only [↓reduceIte, Nat.add_zero] using hcomb_w r0.ar 0
  -- Step 3: Stitch `warmup 2` → `lvl1Loop` directly into `towerRunModel` ≤ `idealTowerRun` (`cfg.warm3 = 0`)!
  let h_l1 : TowerArenaState cfg.m → ℝ := fun ar2 => clamp1 (pmfExp (G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) ar2) valRun)
  have hcomb_run : ∀ (p1 : PMF (IdealRes cfg.m)) (k : TowerArenaState cfg.m → PMF (IdealRunRes cfg.m)),
      pmfExp p1 (fun s => (if 0 < s.uf2 ∨ 0 < s.badStore then (1 : ℝ) else clamp1 (pmfExp (k s.ar) valRun)) +
        (s.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) ≤
      pmfExp (p1.bind fun s => (k s.ar).map fun r =>
        ⟨r.hit, r.ar, s.uf2 + r.uf2, s.badStore + r.badStore, s.nCalls + r.nCalls⟩) valRun := fun p1 k => by
    rw [pmfExp_bind]; refine tsum_le_tsum fun s => ?_; gcongr
    rw [pmfExp_map, ENNReal.ofReal_add (by split_ifs <;> [exact zero_le_one; exact (clamp1_bounds _).1]) (by positivity)]
    by_cases hbad : 0 < s.uf2 ∨ 0 < s.badStore
    · simp only [hbad, ↓reduceIte]
      rw [← ENNReal.ofReal_add zero_le_one (by positivity),
          ← pmfExp_const (k s.ar) (1 + (s.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))]
      refine pmfExp_mono _ fun r => ?_; dsimp only [valRun]
      have hbad2 : r.hit = false ∨ 0 < s.uf2 + r.uf2 ∨ 0 < s.badStore + r.badStore := by omega
      simp only [hbad2, ↓reduceIte, Nat.cast_add]
      have hnn : 0 ≤ (r.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ) := by positivity
      linarith only [hnn]
    · simp only [hbad, ↓reduceIte]
      have hc : ENNReal.ofReal (clamp1 (pmfExp (k s.ar) valRun)) ≤ pmfExp (k s.ar) valRun := by
        rw [ofReal_clamp1]; exact min_le_right _ _
      refine (add_le_add hc le_rfl).trans ?_
      rw [← pmfExp_const (k s.ar) ((s.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))]
      unfold pmfExp; rw [← tsum_add]; refine tsum_le_tsum fun r => ?_
      rw [← mul_add, ← ENNReal.ofReal_add (hvalRun_nn r) (by positivity)]
      gcongr; dsimp only [valRun]; push_cast
      have hle : (if r.hit = false ∨ 0 < r.uf2 ∨ 0 < r.badStore then (1 : ℝ) else 0) ≤
          if r.hit = false ∨ 0 < s.uf2 + r.uf2 ∨ 0 < s.badStore + r.badStore then (1 : ℝ) else 0 := by
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; rcases h1 with h | h | h
          · exact h2 (Or.inl h)
          · exact h2 (Or.inr (Or.inl (by omega)))
          · exact h2 (Or.inr (Or.inr (by omega)))
        · exact zero_le_one
        · exact le_rfl
      linarith only [hle]
  unfold towerRunModel
  rw [G.hWarm3_zero]; simp only [towerWarmupModel, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [topLintegral_bind]
  let _ : MeasurableSpace (Bool × TowerArenaState cfg.m × ℕ) := ⊤
  have : DiscreteMeasurableSpace (Bool × TowerArenaState cfg.m × ℕ) := ⟨fun _ => trivial⟩
  have hstep2' : (∫⁻ w2, topLintegral (if !w2.1 then pure (2, none, w2.2.1, w2.2.2)
      else towerLvl1LoopModel cfg G.hm1 isShort (cfg.n1Outer * cfg.n1Inner) w2.2.1 w2.2.2)
      (fun r => if qMin ≤ r.2.2.2 ∧ r.1 ≠ 1 then (1 : ℝ) else 0) ∂𝒟[towerWarmupModel cfg G.hm1 2 cfg.warm2 (TowerArenaState.empty cfg.m) Q]) ≤
    topLintegral (towerWarmupModel cfg G.hm1 2 cfg.warm2 (TowerArenaState.empty cfg.m) Q)
      (fun w2 => if qMin ≤ w2.2.2 then (if w2.1 then h_l1 w2.2.1 else 1) else 0) := by
    change (∫⁻ w2, _ ∂𝒟[_]) ≤ ∫⁻ w2, _ ∂𝒟[_]
    refine lintegral_mono fun w2 => ?_
    rcases w2 with ⟨_ | _, ar2, q2⟩
    · simp only [Bool.not_false, ↓reduceIte, topLintegral_pure, ne_eq, OfNat.ofNat_ne_one, not_false_eq_true, and_true, Bool.false_eq_true, le_refl]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hq2 : qMin ≤ q2
      · simp only [hq2, ↓reduceIte]; dsimp only [h_l1]; rw [ofReal_clamp1]
        exact le_min (topLintegral_le_one _ fun r => by split_ifs <;> [exact le_rfl; exact zero_le_one]) (hlvl1_le _ ar2 q2)
      · simp only [hq2, ↓reduceIte, ENNReal.ofReal_zero]
        change (∫⁻ r, _ ∂𝒟[_]) ≤ 0
        rw [(lintegral_congr_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun r hr => by
          have := G.towerLvl1LoopModel_q_decr _ ar2 q2 r hr; simp only [show ¬(qMin ≤ r.2.2.2) by omega, false_and, ↓reduceIte, ENNReal.ofReal_zero])).trans lintegral_zero]
  exact hstep2'.trans ((hwarm_le 2 (by decide) (by decide) cfg.warm2 (TowerArenaState.empty cfg.m) Q h_l1 fun _ => clamp1_bounds _).trans (hcomb_run _ _))

end GoodTowerData
end Submission.Tower
