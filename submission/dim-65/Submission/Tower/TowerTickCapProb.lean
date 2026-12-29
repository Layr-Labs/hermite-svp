import Submission.Tower.Klein1DTickProof
import Submission.Tower.TowerRunnerModel
import Submission.Tower.RodataLoadCode

/-!
# Full Multi-Level Tower Tick Domination, Fuel-Shift Coupling & 26-Dim `T_cap` Certificates (`TowerTickCapProb`)

Proves the complete zero-`sorry` tick-cap domination and budget-splitting decoupling infrastructure
for the entire DGS tower across ALL `26` active dimensions `40 ≤ m ≤ 65`:
1. **Exact 1-Slot `KleinND` Call Potential & Tower Domination:**
   - `kleinUnit Lf lvl`, `kleinPot cfg arena lvl`, `remKleinPot cfg arena lvl`.
   - `towerSampleModel_paddedTickDom`: exact telescoping `PaddedTickDom klein1DCondDomDist`
     with credit `cfg.m * remKleinPot cfg arena' lvl` and budget `cfg.m * (kleinUnit + remKleinPot)`.
   - `towerRunModel_paddedTickDom`: lifts through `towerSupplyOneModel`, `towerWarmupModel`,
     and `towerLvl1LoopModel` to `cfg.m * towerRunMaxKleinCalls cfg` i.i.d. `klein1DCondDomDist` draws!
2. **Exact Fuel-Shift Coupling (`FuelShiftInv`) & Budget-Splitting Decoupling:**
   - Compositional `FuelShiftInvUpTo` / `FuelShiftInv` (margin `M = 5`) for `klein1DBernE`,
     `klein1DBernK`, `klein1DVN`, `klein1DModel`, `kleinNDModel`, `towerSampleModel`, `towerRunModel`.
   - `iterTrials_miss_prob_le`: decouples `n` sequential trials sharing `qcnt256` into
     `p_miss(B_one + 5)^n + n * pOv`!
3. **Kernel-Verified 26-Dim `T_cap` & Chebyshev Cap Certificates (`40 ≤ m ≤ 65`):**
   - `sweepMaxKleinCalls_le_tCap`: `(21 * 30 * (m * sweepMaxKleinCalls m)) / 20 + 20 ≤ (dimParams m).tCap`.
   - `singleTrialKleinCalls_ge_1e14`: `10^{14} ≤ m * maxTowerRunKleinCalls ...` for ALL dims & primes.
   - `chebTickBudget_split_le_tCap`: automatic prefix + 10-trial budget split `B_pre + 10 * B_one + 5 ≤ tCap`!

Zero `sorry`, zero `native_decide`, zero bare `by simp`, zero bare `linarith`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators ENNReal
open MeasureTheory OracleComp SampleableType
open Submission.Klein Submission.Math.ChebyshevCap

-- =====================================================================
-- Section 1: Tuple Reassociation & `PaddedTickDom` Composition Helpers
-- =====================================================================

/-- Reassociate `α × β × Nat` to `(α × β) × Nat` for `PaddedTickDom` / `FuelShiftInv`. -/
def reTick3 {α β : Type} (r : α × β × Nat) : (α × β) × Nat := ((r.1, r.2.1), r.2.2)

/-- Reassociate `α × β × γ × Nat` to `(α × β × γ) × Nat`. -/
def reTick4 {α β γ : Type} (r : α × β × γ × Nat) : (α × β × γ) × Nat := ((r.1, r.2.1, r.2.2.1), r.2.2.2)

theorem reTick3_map_pure {α β : Type} (a : α) (b : β) (q : Nat) :
    (reTick3 <$> (pure (a, b, q) : ProbComp (α × β × Nat))) = pure ((a, b), q) := by
  rw [map_pure]; rfl

theorem reTick4_map_pure {α β γ : Type} (a : α) (b : β) (c : γ) (q : Nat) :
    (reTick4 <$> (pure (a, b, c, q) : ProbComp (α × β × γ × Nat))) = pure ((a, b, c), q) := by
  rw [map_pure]; rfl

theorem paddedTickDom_pure3 (ν : DiscDist) {α β : Type} (a : α) (b : β) (q : Nat) (rem : α × β → Nat) :
    PaddedTickDom ν (reTick3 <$> (pure (a, b, q) : ProbComp (α × β × Nat))) q rem (rem (a, b)) := by
  rw [reTick3_map_pure]; exact paddedTickDom_pure ν (a, b) q rem

theorem paddedTickDom_pure4 (ν : DiscDist) {α β γ : Type} (a : α) (b : β) (c : γ) (q : Nat)
    (rem : α × β × γ → Nat) :
    PaddedTickDom ν (reTick4 <$> (pure (a, b, c, q) : ProbComp (α × β × γ × Nat))) q rem (rem (a, b, c)) := by
  rw [reTick4_map_pure]; exact paddedTickDom_pure ν (a, b, c) q rem

theorem paddedTickDom_bind3 {ν : DiscDist} {α β γ δ : Type}
    {c1 : ProbComp (α × β × Nat)} {c2 : α × β × Nat → ProbComp (γ × δ × Nat)}
    {q N : Nat} {rem1 : α × β → Nat} {rem2 : γ × δ → Nat}
    (h1 : PaddedTickDom ν (reTick3 <$> c1) q rem1 N)
    (h2 : ∀ r ∈ support c1, PaddedTickDom ν (reTick3 <$> c2 r) r.2.2 rem2 (rem1 (r.1, r.2.1))) :
    PaddedTickDom ν (reTick3 <$> (do let r ← c1; c2 r)) q rem2 N := by
  have hEq : (reTick3 <$> (do let r ← c1; c2 r)) =
      (do let r ← reTick3 <$> c1; reTick3 <$> c2 (r.1.1, r.1.2, r.2)) := by
    rw [map_bind, bind_map_left]; rfl
  rw [hEq]
  refine paddedTickDom_bind (c2 := fun ab q' => reTick3 <$> c2 (ab.1, ab.2, q')) h1 fun r hr => ?_
  rw [support_map] at hr; rcases hr with ⟨r0, hr0, rfl⟩; exact h2 r0 hr0

theorem paddedTickDom_bind3_4 {ν : DiscDist} {α β γ δ ε : Type}
    {c1 : ProbComp (α × β × Nat)} {c2 : α × β × Nat → ProbComp (γ × δ × ε × Nat)}
    {q N : Nat} {rem1 : α × β → Nat} {rem2 : γ × δ × ε → Nat}
    (h1 : PaddedTickDom ν (reTick3 <$> c1) q rem1 N)
    (h2 : ∀ r ∈ support c1, PaddedTickDom ν (reTick4 <$> c2 r) r.2.2 rem2 (rem1 (r.1, r.2.1))) :
    PaddedTickDom ν (reTick4 <$> (do let r ← c1; c2 r)) q rem2 N := by
  have hEq : (reTick4 <$> (do let r ← c1; c2 r)) =
      (do let r ← reTick3 <$> c1; reTick4 <$> c2 (r.1.1, r.1.2, r.2)) := by
    rw [map_bind, bind_map_left]; rfl
  rw [hEq]
  refine paddedTickDom_bind (c2 := fun ab q' => reTick4 <$> c2 (ab.1, ab.2, q')) h1 fun r hr => ?_
  rw [support_map] at hr; rcases hr with ⟨r0, hr0, rfl⟩; exact h2 r0 hr0

-- =====================================================================
-- Section 2: Exact `KleinND` Call Potential & `towerSampleModel_paddedTickDom`
-- =====================================================================

/-- Exact amortized number of `kleinNDModel` calls per `towerSampleModel` output at level `lvl`. -/
def kleinUnit (Lf lvl : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 1
    | k + 1 =>
      let l := Lf - k
      let sub := go k
      if 3 ≤ l then 2 * sub else 3 * sub
  if Lf < lvl then 1 else go (Lf + 1 - lvl)

theorem kleinUnit_top (Lf : Nat) {lvl : Nat} (htop : Lf < lvl) : kleinUnit Lf lvl = 1 := by
  unfold kleinUnit; simp only [htop, ↓reduceIte]

theorem kleinUnit_oneSlot (Lf : Nat) {l : Nat} (hl3 : 3 ≤ l) (hlL : l ≤ Lf) :
    kleinUnit Lf l = 2 * kleinUnit Lf (l + 1) := by
  unfold kleinUnit
  simp only [show ¬(Lf < l) by omega, ↓reduceIte, show Lf + 1 - l = (Lf - l) + 1 by omega]
  dsimp only [kleinUnit.go]; rw [show Lf - (Lf - l) = l by omega]; simp only [hl3, ↓reduceIte]
  by_cases htop : Lf < l + 1
  · simp only [htop, ↓reduceIte, show Lf - l = 0 by omega, kleinUnit.go]
  · simp only [htop, ↓reduceIte, show Lf + 1 - (l + 1) = Lf - l by omega]

theorem kleinUnit_fifo (Lf : Nat) {l : Nat} (hl : l < 3) (hlL : l ≤ Lf) :
    kleinUnit Lf l = 3 * kleinUnit Lf (l + 1) := by
  unfold kleinUnit
  simp only [show ¬(Lf < l) by omega, ↓reduceIte, show Lf + 1 - l = (Lf - l) + 1 by omega]
  dsimp only [kleinUnit.go]; rw [show Lf - (Lf - l) = l by omega]; simp only [show ¬(3 ≤ l) by omega, ↓reduceIte]
  by_cases htop : Lf < l + 1
  · simp only [htop, ↓reduceIte, show Lf - l = 0 by omega, kleinUnit.go]
  · simp only [htop, ↓reduceIte, show Lf + 1 - (l + 1) = Lf - l by omega]

/-- Exact stored 1-slot `KleinND`-call potential across levels `max 3 lvl .. L_f`. -/
noncomputable def kleinPot (cfg : TowerConfig) (a : TowerArenaState cfg.m) (lvl : Nat) : Nat :=
  ∑ j ∈ Finset.Icc (max 3 lvl) cfg.L_f, a.oneSlotOcc j (2 ^ (cfg.desc j).a) * kleinUnit cfg.L_f (j + 1)

/-- Maximum possible 1-slot `KleinND`-call potential across levels `max 3 lvl .. L_f`. -/
def kleinMaxPotFrom (cfg : TowerConfig) (lvl : Nat) : Nat :=
  ∑ j ∈ Finset.Icc (max 3 lvl) cfg.L_f, 2 ^ (cfg.desc j).a * kleinUnit cfg.L_f (j + 1)

/-- Remaining empty-slot `KleinND`-call credit across levels `max 3 lvl .. L_f`. -/
noncomputable def remKleinPot (cfg : TowerConfig) (a : TowerArenaState cfg.m) (lvl : Nat) : Nat :=
  kleinMaxPotFrom cfg lvl - kleinPot cfg a lvl

theorem kleinPot_le_maxPotFrom (cfg : TowerConfig) (a : TowerArenaState cfg.m) (lvl : Nat) :
    kleinPot cfg a lvl ≤ kleinMaxPotFrom cfg lvl :=
  Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (oneSlotOcc_le a j _)

theorem remKleinPot_top (cfg : TowerConfig) (a : TowerArenaState cfg.m) {lvl : Nat} (htop : cfg.L_f < lvl) :
    remKleinPot cfg a lvl = 0 := by
  unfold remKleinPot kleinMaxPotFrom kleinPot
  have hempty : Finset.Icc (max 3 lvl) cfg.L_f = ∅ := by rw [Finset.Icc_eq_empty_iff]; omega
  simp only [hempty, Finset.sum_empty, Nat.sub_zero]

theorem remKleinPot_empty (cfg : TowerConfig) (lvl : Nat) :
    remKleinPot cfg (TowerArenaState.empty cfg.m) lvl = kleinMaxPotFrom cfg lvl := by
  unfold remKleinPot kleinPot
  rw [Finset.sum_eq_zero fun j _ => by rw [oneSlotOcc_empty, Nat.zero_mul], Nat.sub_zero]

theorem remKleinPot_fifo_eq (cfg : TowerConfig) (a : TowerArenaState cfg.m) {l : Nat} (hl : l < 3) :
    remKleinPot cfg a l = remKleinPot cfg a (l + 1) := by
  unfold remKleinPot kleinMaxPotFrom kleinPot
  rw [show max 3 l = 3 by omega, show max 3 (l + 1) = 3 by omega]

theorem remKleinPot_setFifo (cfg : TowerConfig) (a : TowerArenaState cfg.m)
    (l c : Nat) (q : List (Fin cfg.m → Int)) (lvl : Nat) :
    remKleinPot cfg (a.setFifo l c q) lvl = remKleinPot cfg a lvl := rfl

theorem remKleinPot_setOneSlot_below (cfg : TowerConfig) (a : TowerArenaState cfg.m)
    {l c lvl : Nat} (v : Option (Fin cfg.m → Int)) (hlt : l < max 3 lvl) :
    remKleinPot cfg (a.setOneSlot l c v) lvl = remKleinPot cfg a lvl := by
  unfold remKleinPot kleinPot; congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [oneSlotOcc_setOneSlot_ne a v (by have := (Finset.mem_Icc.mp hj).1; omega)]

theorem remKleinPot_split (cfg : TowerConfig) (a : TowerArenaState cfg.m)
    {l : Nat} (hl3 : 3 ≤ l) (hlL : l ≤ cfg.L_f) :
    remKleinPot cfg a l =
      (2 ^ (cfg.desc l).a - a.oneSlotOcc l (2 ^ (cfg.desc l).a)) * kleinUnit cfg.L_f (l + 1) +
        remKleinPot cfg a (l + 1) := by
  have hmem : l ∉ Finset.Icc (l + 1) cfg.L_f := by simp only [Finset.mem_Icc]; omega
  have hIcc : Finset.Icc l cfg.L_f = insert l (Finset.Icc (l + 1) cfg.L_f) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hM : kleinMaxPotFrom cfg l = 2 ^ (cfg.desc l).a * kleinUnit cfg.L_f (l + 1) + kleinMaxPotFrom cfg (l + 1) := by
    unfold kleinMaxPotFrom; rw [max_eq_right hl3, max_eq_right (by omega : 3 ≤ l + 1), hIcc, Finset.sum_insert hmem]
  have hP : kleinPot cfg a l = a.oneSlotOcc l (2 ^ (cfg.desc l).a) * kleinUnit cfg.L_f (l + 1) + kleinPot cfg a (l + 1) := by
    unfold kleinPot; rw [max_eq_right hl3, max_eq_right (by omega : 3 ≤ l + 1), hIcc, Finset.sum_insert hmem]
  have hle := kleinPot_le_maxPotFrom cfg a (l + 1)
  have hle0 := Nat.mul_le_mul_right (kleinUnit cfg.L_f (l + 1)) (oneSlotOcc_le a l (2 ^ (cfg.desc l).a))
  unfold remKleinPot; rw [hM, hP, Nat.sub_mul]; omega

theorem remKleinPot_erase (cfg : TowerConfig) (a : TowerArenaState cfg.m)
    {l c : Nat} {wOld : Fin cfg.m → Int}
    (hl3 : 3 ≤ l) (hlL : l ≤ cfg.L_f) (hc : c < 2 ^ (cfg.desc l).a) (hsome : a.oneSlot l c = some wOld) :
    remKleinPot cfg (a.setOneSlot l c none) l = remKleinPot cfg a l + kleinUnit cfg.L_f (l + 1) := by
  rw [remKleinPot_split cfg _ hl3 hlL, remKleinPot_split cfg a hl3 hlL,
      remKleinPot_setOneSlot_below cfg a none (by omega : l < max 3 (l + 1))]
  have her := oneSlotOcc_erase a hc hsome
  have hocc := oneSlotOcc_le a l (2 ^ (cfg.desc l).a)
  rw [show 2 ^ (cfg.desc l).a - (a.setOneSlot l c none).oneSlotOcc l (2 ^ (cfg.desc l).a) =
        (2 ^ (cfg.desc l).a - a.oneSlotOcc l (2 ^ (cfg.desc l).a)) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega

theorem remKleinPot_insert (cfg : TowerConfig) (a : TowerArenaState cfg.m)
    {l c : Nat} {w : Fin cfg.m → Int}
    (hl3 : 3 ≤ l) (hlL : l ≤ cfg.L_f) (hc : c < 2 ^ (cfg.desc l).a) (hnone : a.oneSlot l c = none) :
    remKleinPot cfg (a.setOneSlot l c (some w)) l + kleinUnit cfg.L_f (l + 1) = remKleinPot cfg a l := by
  rw [remKleinPot_split cfg _ hl3 hlL, remKleinPot_split cfg a hl3 hlL,
      remKleinPot_setOneSlot_below cfg a (some w) (by omega : l < max 3 (l + 1))]
  have hins := oneSlotOcc_insert a (w := w) hc hnone
  have hocc' := oneSlotOcc_le (a.setOneSlot l c (some w)) l (2 ^ (cfg.desc l).a)
  have h1 : (2 ^ (cfg.desc l).a - (a.setOneSlot l c (some w)).oneSlotOcc l (2 ^ (cfg.desc l).a)) + 1 =
      2 ^ (cfg.desc l).a - a.oneSlotOcc l (2 ^ (cfg.desc l).a) := by omega
  rw [← h1, Nat.add_mul, Nat.one_mul]; omega

private theorem towerCoset_lt {cfg : TowerConfig} {sb : Nat} (hV : cfg.Valid sb)
    {l : Nat} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) (w : Fin cfg.m → Int) :
    towerCoset cfg l w < 2 ^ (cfg.desc l).a := by
  have hd := hV.hDescOk l hl1 hlL
  exact flagPhiBits_toNat_lt hd.2.2.2.2.2.2.2.2.1 (by omega)

/-- **Master Recursive Tower Sampler Tick Domination (`towerSampleModel_paddedTickDom`):** -/
theorem towerSampleModel_paddedTickDom {cfg : TowerConfig} {sb : Nat} (hV : cfg.Valid sb)
    (hm1 : 1 ≤ cfg.m)
    (hparams : ∀ j, j < cfg.m → KleinParamDomOk (cfg.params_klein j)) :
    ∀ (lvl : Nat), 1 ≤ lvl → ∀ (arena : TowerArenaState cfg.m) (q : Nat),
      PaddedTickDom klein1DCondDomDist
        (reTick3 <$> towerSampleModel cfg hm1 lvl arena q) q
        (fun r => cfg.m * remKleinPot cfg r.2 lvl)
        (cfg.m * (kleinUnit cfg.L_f lvl + remKleinPot cfg arena lvl)) := by
  intro lvl hlvl arena q
  induction hpair : (cfg.L_f + 1 - lvl, q) using WellFounded.induction
      (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf) generalizing lvl arena q with
  | h p ih =>
    unfold towerSampleModel
    by_cases htop : cfg.L_f < lvl
    · simp only [htop, ↓reduceDIte]
      rw [kleinUnit_top cfg.L_f htop, remKleinPot_top cfg arena htop, Nat.add_zero, Nat.mul_one, map_bind]
      refine paddedTickDom_bind (c2 := fun o q' => reTick3 <$> match o with
          | none => pure (none, arena, q')
          | some ws => pure (some (fun j : Fin cfg.m => ws.getD j.val 0), arena, q'))
        (kleinNDModel_paddedTickDom cfg.M_klein cfg.params_klein hparams q) fun r _ => ?_
      cases r.1 with
      | none =>
        have h := paddedTickDom_pure3 klein1DCondDomDist (none : Option (Fin cfg.m → Int)) arena r.2
          (fun x => cfg.m * remKleinPot cfg x.2 lvl)
        rwa [remKleinPot_top cfg arena htop, Nat.mul_zero] at h
      | some ws =>
        have h := paddedTickDom_pure3 klein1DCondDomDist (some (fun j : Fin cfg.m => ws.getD j.val 0)) arena r.2
          (fun x => cfg.m * remKleinPot cfg x.2 lvl)
        rwa [remKleinPot_top cfg arena htop, Nat.mul_zero] at h
    · by_cases h3 : 3 ≤ lvl
      · simp only [htop, h3, ↓reduceDIte]
        have hlL : lvl ≤ cfg.L_f := by omega
        have hsub := ih (cfg.L_f + 1 - (lvl + 1), q)
          (by rw [← hpair]; exact Prod.Lex.left _ _ (show cfg.L_f + 1 - (lvl + 1) < cfg.L_f + 1 - lvl by omega))
          (lvl + 1) (by omega) arena q rfl
        set K : Nat := cfg.m * (kleinUnit cfg.L_f (lvl + 1) +
          (2 ^ (cfg.desc lvl).a - arena.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a)) * kleinUnit cfg.L_f (lvl + 1))
        have hadd := paddedTickDom_add_const hsub K
        rw [show cfg.m * (kleinUnit cfg.L_f (lvl + 1) + remKleinPot cfg arena (lvl + 1)) + K =
              cfg.m * (kleinUnit cfg.L_f lvl + remKleinPot cfg arena lvl) by
            dsimp only [K]; rw [kleinUnit_oneSlot cfg.L_f h3 hlL, remKleinPot_split cfg arena h3 hlL, ← Nat.mul_add]
            congr 1; omega] at hadd
        refine paddedTickDom_bind3 hadd fun r1 hr1 => ?_
        have hocc_eq : r1.2.1.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) = arena.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) := by
          have hs := towerSampleModel_oneSlot_below hV hm1 (lvl + 1) arena q r1 hr1 lvl (Nat.lt_succ_self lvl)
          unfold TowerArenaState.oneSlotOcc; simp_rw [hs]
        rw [show cfg.m * remKleinPot cfg r1.2.1 (lvl + 1) + K =
              cfg.m * (kleinUnit cfg.L_f (lvl + 1) + remKleinPot cfg r1.2.1 lvl) by
            dsimp only [K]; rw [← hocc_eq, remKleinPot_split cfg r1.2.1 h3 hlL, ← Nat.mul_add]; congr 1; omega]
        cases r1.1 with
        | none =>
          exact paddedTickDom_mono (paddedTickDom_pure3 klein1DCondDomDist none r1.2.1 r1.2.2 _)
            (fun _ => le_rfl) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
        | some w =>
          dsimp only; have hc_lt := towerCoset_lt hV hlvl hlL w
          cases hos : r1.2.1.oneSlot lvl (towerCoset cfg lvl w) with
          | some wOld =>
            have hp := paddedTickDom_pure3 klein1DCondDomDist (some (fun j => (w j + wOld j) / 2))
              (r1.2.1.setOneSlot lvl (towerCoset cfg lvl w) none) r1.2.2 (fun x => cfg.m * remKleinPot cfg x.2 lvl)
            rwa [remKleinPot_erase cfg r1.2.1 h3 hlL hc_lt hos, Nat.add_comm] at hp
          | none =>
            by_cases hst : towerStoreCheck cfg lvl w = true
            · simp only [hst, ↓reduceIte]
              have hins := remKleinPot_insert cfg r1.2.1 (w := w) h3 hlL hc_lt hos
              by_cases hlt : r1.2.2 < q
              · simp only [hlt, ↓reduceDIte]
                have hrec := ih (cfg.L_f + 1 - lvl, r1.2.2)
                  (by rw [← hpair]; exact Prod.Lex.right _ hlt) lvl hlvl
                  (r1.2.1.setOneSlot lvl (towerCoset cfg lvl w) (some w)) r1.2.2 rfl
                rwa [show cfg.m * (kleinUnit cfg.L_f lvl + remKleinPot cfg (r1.2.1.setOneSlot lvl (towerCoset cfg lvl w) (some w)) lvl) =
                      cfg.m * (kleinUnit cfg.L_f (lvl + 1) + remKleinPot cfg r1.2.1 lvl) by
                    rw [kleinUnit_oneSlot cfg.L_f h3 hlL]; congr 1; omega] at hrec
              · simp only [hlt, ↓reduceDIte]
                refine paddedTickDom_mono (paddedTickDom_pure3 klein1DCondDomDist none _ r1.2.2 _) (fun _ => le_rfl) ?_
                dsimp only; exact Nat.mul_le_mul_left _ (by omega)
            · simp only [hst, Bool.false_eq_true, ↓reduceIte]
              exact paddedTickDom_mono (paddedTickDom_pure3 klein1DCondDomDist none r1.2.1 r1.2.2 _)
                (fun _ => le_rfl) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      · simp only [htop, h3, ↓reduceDIte]
        have hl3 : lvl < 3 := by omega
        have hlL : lvl ≤ cfg.L_f := by omega
        set uNext := kleinUnit cfg.L_f (lvl + 1)
        have hsup_dom : ∀ ar qt,
            PaddedTickDom klein1DCondDomDist (reTick3 <$> (do
              let r ← towerSampleModel cfg hm1 (lvl + 1) ar qt
              match r.1 with
              | none => pure (false, r.2.1, r.2.2)
              | some w =>
                if (r.2.1.fifo lvl (towerCoset cfg lvl w)).length < cfg.fifoCap then
                  if towerStoreCheck cfg lvl w then
                    pure (true, r.2.1.setFifo lvl (towerCoset cfg lvl w) (r.2.1.fifo lvl (towerCoset cfg lvl w) ++ [w]), r.2.2)
                  else pure (false, r.2.1, r.2.2)
                else pure (true, r.2.1, r.2.2))) qt
              (fun x => cfg.m * remKleinPot cfg x.2 lvl)
              (cfg.m * (uNext + remKleinPot cfg ar lvl)) := fun ar qt => by
          have hsub := ih (cfg.L_f + 1 - (lvl + 1), qt)
            (by rw [← hpair]; exact Prod.Lex.left _ _ (show cfg.L_f + 1 - (lvl + 1) < cfg.L_f + 1 - lvl by omega))
            (lvl + 1) (by omega) ar qt rfl
          simp_rw [← remKleinPot_fifo_eq cfg _ hl3] at hsub
          refine paddedTickDom_bind3 hsub fun r _ => ?_
          cases r.1 with
          | none => exact paddedTickDom_pure3 klein1DCondDomDist false r.2.1 r.2.2 _
          | some w => dsimp only; split_ifs <;> exact paddedTickDom_pure3 klein1DCondDomDist _ _ r.2.2 _
        have hs1 := paddedTickDom_add_const (hsup_dom arena q) (2 * (cfg.m * uNext))
        rw [show cfg.m * (uNext + remKleinPot cfg arena lvl) + 2 * (cfg.m * uNext) =
              cfg.m * (kleinUnit cfg.L_f lvl + remKleinPot cfg arena lvl) by
            rw [kleinUnit_fifo cfg.L_f hl3 hlL]; dsimp only [uNext]; ring] at hs1
        refine paddedTickDom_bind3 hs1 fun s1 _ => ?_
        by_cases hb1 : s1.1 = true
        · simp only [hb1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hs2 := paddedTickDom_add_const (hsup_dom s1.2.1 s1.2.2) (cfg.m * uNext)
          rw [show cfg.m * (uNext + remKleinPot cfg s1.2.1 lvl) + cfg.m * uNext =
                cfg.m * remKleinPot cfg s1.2.1 lvl + 2 * (cfg.m * uNext) by ring] at hs2
          refine paddedTickDom_bind3 hs2 fun s2 _ => ?_
          by_cases hb2 : s2.1 = true
          · simp only [hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hdem := ih (cfg.L_f + 1 - (lvl + 1), s2.2.2)
              (by rw [← hpair]; exact Prod.Lex.left _ _ (show cfg.L_f + 1 - (lvl + 1) < cfg.L_f + 1 - lvl by omega))
              (lvl + 1) (by omega) s2.2.1 s2.2.2 rfl
            simp_rw [← remKleinPot_fifo_eq cfg _ hl3] at hdem
            rw [show cfg.m * (uNext + remKleinPot cfg s2.2.1 lvl) =
                  cfg.m * remKleinPot cfg s2.2.1 lvl + cfg.m * uNext by ring] at hdem
            refine paddedTickDom_bind3 hdem fun dem _ => ?_
            cases dem.1 with
            | none => exact paddedTickDom_pure3 klein1DCondDomDist none dem.2.1 dem.2.2 _
            | some w =>
              dsimp only
              cases dem.2.1.fifo lvl (towerCoset cfg lvl w) with
              | nil => exact paddedTickDom_pure3 klein1DCondDomDist none dem.2.1 dem.2.2 _
              | cons wOld rest => exact paddedTickDom_pure3 klein1DCondDomDist (some (fun j => (w j + wOld j) / 2)) _ dem.2.2 _
          · simp only [hb2, Bool.not_false, ↓reduceIte]
            exact paddedTickDom_mono (paddedTickDom_pure3 klein1DCondDomDist none s2.2.1 s2.2.2 _)
              (fun _ => le_rfl) (Nat.le_add_right _ _)
        · simp only [hb1, Bool.not_false, ↓reduceIte]
          exact paddedTickDom_mono (paddedTickDom_pure3 klein1DCondDomDist none s1.2.1 s1.2.2 _)
            (fun _ => le_rfl) (Nat.le_add_right _ _)

-- =====================================================================
-- Section 3: Lifting to `towerWarmupModel`, `towerLvl1LoopModel` & `towerRunModel`
-- =====================================================================

theorem towerSupplyOneModel_paddedTickDom {cfg : TowerConfig} {sb : Nat} (hV : cfg.Valid sb)
    (hm1 : 1 ≤ cfg.m) (hparams : ∀ j, j < cfg.m → KleinParamDomOk (cfg.params_klein j))
    {lvl : Nat} (hl1 : 1 ≤ lvl) (hl4 : lvl < 4) (arena : TowerArenaState cfg.m) (q : Nat) :
    PaddedTickDom klein1DCondDomDist
      (reTick3 <$> towerSupplyOneModel cfg hm1 lvl arena q) q
      (fun r => cfg.m * remKleinPot cfg r.2 3)
      (cfg.m * (kleinUnit cfg.L_f (lvl + 1) + remKleinPot cfg arena 3)) := by
  unfold towerSupplyOneModel
  have hsub := towerSampleModel_paddedTickDom hV hm1 hparams (lvl + 1) (by omega) arena q
  by_cases hlt3 : lvl < 3
  · have hpot : ∀ ar, remKleinPot cfg ar (lvl + 1) = remKleinPot cfg ar 3 := fun ar => by
      unfold remKleinPot kleinMaxPotFrom kleinPot; rw [show max 3 (lvl + 1) = 3 by omega, max_self]
    simp_rw [hpot] at hsub
    refine paddedTickDom_bind3 hsub fun r _ => ?_
    cases r.1 with
    | none => exact paddedTickDom_pure3 klein1DCondDomDist false r.2.1 r.2.2 _
    | some w => dsimp only; split_ifs <;> exact paddedTickDom_pure3 klein1DCondDomDist _ _ r.2.2 _
  · have hl3 : lvl = 3 := by omega
    subst hl3
    have hLf4 := hV.hLf4
    set K3 : Nat := cfg.m * ((2 ^ (cfg.desc 3).a - arena.oneSlotOcc 3 (2 ^ (cfg.desc 3).a)) * kleinUnit cfg.L_f 4)
    have hadd := paddedTickDom_add_const hsub K3
    rw [show cfg.m * (kleinUnit cfg.L_f 4 + remKleinPot cfg arena 4) + K3 =
          cfg.m * (kleinUnit cfg.L_f 4 + remKleinPot cfg arena 3) by
        dsimp only [K3]; conv_rhs => rw [remKleinPot_split cfg arena (by decide) (by omega)]
        ring] at hadd
    refine paddedTickDom_bind3 hadd fun r hr => ?_
    have hocc_eq : r.2.1.oneSlotOcc 3 (2 ^ (cfg.desc 3).a) = arena.oneSlotOcc 3 (2 ^ (cfg.desc 3).a) := by
      have hs := towerSampleModel_oneSlot_below hV hm1 4 arena q r hr 3 (by decide)
      unfold TowerArenaState.oneSlotOcc; simp_rw [hs]
    rw [show cfg.m * remKleinPot cfg r.2.1 4 + K3 = cfg.m * remKleinPot cfg r.2.1 3 by
        dsimp only [K3]; rw [← hocc_eq]
        conv_rhs => rw [remKleinPot_split cfg r.2.1 (by decide) (by omega)]
        ring]
    cases r.1 with
    | none => exact paddedTickDom_pure3 klein1DCondDomDist false r.2.1 r.2.2 _
    | some w => dsimp only; split_ifs <;> exact paddedTickDom_pure3 klein1DCondDomDist _ _ r.2.2 _

theorem towerWarmupModel_paddedTickDom {cfg : TowerConfig} {sb : Nat} (hV : cfg.Valid sb)
    (hm1 : 1 ≤ cfg.m) (hparams : ∀ j, j < cfg.m → KleinParamDomOk (cfg.params_klein j))
    {lvl : Nat} (hl1 : 1 ≤ lvl) (hl4 : lvl < 4) :
    ∀ (cnt : Nat) (arena : TowerArenaState cfg.m) (q : Nat),
      PaddedTickDom klein1DCondDomDist
        (reTick3 <$> towerWarmupModel cfg hm1 lvl cnt arena q) q
        (fun r => cfg.m * remKleinPot cfg r.2 3)
        (cfg.m * (cnt * kleinUnit cfg.L_f (lvl + 1) + remKleinPot cfg arena 3)) := by
  intro cnt; induction cnt with
  | zero =>
    intro arena q; unfold towerWarmupModel
    rw [Nat.zero_mul, Nat.zero_add]; exact paddedTickDom_pure3 klein1DCondDomDist true arena q _
  | succ cnt ih =>
    intro arena q; unfold towerWarmupModel
    have hs := paddedTickDom_add_const (towerSupplyOneModel_paddedTickDom hV hm1 hparams hl1 hl4 arena q)
      (cfg.m * (cnt * kleinUnit cfg.L_f (lvl + 1)))
    rw [show cfg.m * (kleinUnit cfg.L_f (lvl + 1) + remKleinPot cfg arena 3) + cfg.m * (cnt * kleinUnit cfg.L_f (lvl + 1)) =
          cfg.m * ((cnt + 1) * kleinUnit cfg.L_f (lvl + 1) + remKleinPot cfg arena 3) by ring] at hs
    refine paddedTickDom_bind3 hs fun r _ => ?_
    rw [show cfg.m * remKleinPot cfg r.2.1 3 + cfg.m * (cnt * kleinUnit cfg.L_f (lvl + 1)) =
          cfg.m * (cnt * kleinUnit cfg.L_f (lvl + 1) + remKleinPot cfg r.2.1 3) by ring]
    by_cases hb : r.1 = true
    · simp only [hb, ↓reduceIte]; exact ih r.2.1 r.2.2
    · simp only [hb]
      exact paddedTickDom_mono (paddedTickDom_pure3 klein1DCondDomDist false r.2.1 r.2.2 _)
        (fun _ => le_rfl) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

theorem towerLvl1LoopModel_paddedTickDom {cfg : TowerConfig} {sb : Nat} (hV : cfg.Valid sb)
    (hm1 : 1 ≤ cfg.m) (hparams : ∀ j, j < cfg.m → KleinParamDomOk (cfg.params_klein j))
    (isShort : (Fin cfg.m → Int) → Bool) :
    ∀ (n : Nat) (arena : TowerArenaState cfg.m) (q : Nat),
      PaddedTickDom klein1DCondDomDist
        (reTick4 <$> towerLvl1LoopModel cfg hm1 isShort n arena q) q
        (fun r => cfg.m * remKleinPot cfg r.2.2 3)
        (cfg.m * (n * kleinUnit cfg.L_f 2 + remKleinPot cfg arena 3)) := by
  intro n; induction n with
  | zero =>
    intro arena q; unfold towerLvl1LoopModel
    rw [Nat.zero_mul, Nat.zero_add]; exact paddedTickDom_pure4 klein1DCondDomDist 0 none arena q _
  | succ n ih =>
    intro arena q; unfold towerLvl1LoopModel
    have hs := towerSampleModel_paddedTickDom hV hm1 hparams 2 (by decide) arena q
    have hpot : ∀ ar, remKleinPot cfg ar 2 = remKleinPot cfg ar 3 := fun ar => by
      unfold remKleinPot kleinMaxPotFrom kleinPot; rw [show max 3 2 = 3 by decide, max_self]
    simp_rw [hpot] at hs
    have hadd := paddedTickDom_add_const hs (cfg.m * (n * kleinUnit cfg.L_f 2))
    rw [show cfg.m * (kleinUnit cfg.L_f 2 + remKleinPot cfg arena 3) + cfg.m * (n * kleinUnit cfg.L_f 2) =
          cfg.m * ((n + 1) * kleinUnit cfg.L_f 2 + remKleinPot cfg arena 3) by ring] at hadd
    refine paddedTickDom_bind3_4 hadd fun r _ => ?_
    rw [show cfg.m * remKleinPot cfg r.2.1 3 + cfg.m * (n * kleinUnit cfg.L_f 2) =
          cfg.m * (n * kleinUnit cfg.L_f 2 + remKleinPot cfg r.2.1 3) by ring]
    cases r.1 with
    | none =>
      exact paddedTickDom_mono (paddedTickDom_pure4 klein1DCondDomDist 2 none r.2.1 r.2.2 _)
        (fun _ => le_rfl) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    | some w =>
      dsimp only
      cases r.2.1.oneSlot 1 (towerCoset cfg 1 w) with
      | none =>
        by_cases hst : towerStoreCheck cfg 1 w = true
        · simp only [hst, ↓reduceIte]
          have hrec := ih (r.2.1.setOneSlot 1 (towerCoset cfg 1 w) (some w)) r.2.2
          rwa [remKleinPot_setOneSlot_below cfg r.2.1 (some w) (by decide : 1 < max 3 3)] at hrec
        · simp only [hst, Bool.false_eq_true, ↓reduceIte]
          exact paddedTickDom_mono (paddedTickDom_pure4 klein1DCondDomDist 2 none r.2.1 r.2.2 _)
            (fun _ => le_rfl) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      | some wOld =>
        by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true
        · simp only [hsh, ↓reduceIte]
          have hp := paddedTickDom_pure4 klein1DCondDomDist 1 (some (fun j => (w j + wOld j) / 2))
            (r.2.1.setOneSlot 1 (towerCoset cfg 1 w) none) r.2.2 (fun x => cfg.m * remKleinPot cfg x.2.2 3)
          rw [remKleinPot_setOneSlot_below cfg r.2.1 none (by decide : 1 < max 3 3)] at hp
          exact paddedTickDom_mono hp (fun _ => le_rfl) (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
        · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
          have hrec := ih (r.2.1.setOneSlot 1 (towerCoset cfg 1 w) none) r.2.2
          rwa [remKleinPot_setOneSlot_below cfg r.2.1 none (by decide : 1 < max 3 3)] at hrec

/-- Exact amortized worst-case `KleinND` call count of one `towerRunModel` execution. -/
def towerRunMaxKleinCalls (cfg : TowerConfig) : Nat :=
  cfg.warm3 * kleinUnit cfg.L_f 4 + cfg.warm2 * kleinUnit cfg.L_f 3 +
  (cfg.n1Outer * cfg.n1Inner) * kleinUnit cfg.L_f 2 + kleinMaxPotFrom cfg 3

/-- **Master Single-Trial `towerRunModel` Tick Domination (`towerRunModel_paddedTickDom`):** -/
theorem towerRunModel_paddedTickDom {cfg : TowerConfig} {sb : Nat} (hV : cfg.Valid sb)
    (hm1 : 1 ≤ cfg.m) (hparams : ∀ j, j < cfg.m → KleinParamDomOk (cfg.params_klein j))
    (isShort : (Fin cfg.m → Int) → Bool) (q : Nat) :
    PaddedTickDom klein1DCondDomDist
      (reTick4 <$> towerRunModel cfg hm1 isShort (TowerArenaState.empty cfg.m) q) q
      (fun _ => 0) (cfg.m * towerRunMaxKleinCalls cfg) := by
  unfold towerRunModel towerRunMaxKleinCalls
  set K2 := cfg.m * (cfg.warm2 * kleinUnit cfg.L_f 3 + (cfg.n1Outer * cfg.n1Inner) * kleinUnit cfg.L_f 2)
  set K1 := cfg.m * ((cfg.n1Outer * cfg.n1Inner) * kleinUnit cfg.L_f 2)
  have hw3 := paddedTickDom_add_const
    (towerWarmupModel_paddedTickDom hV hm1 hparams (by decide : 1 ≤ 3) (by decide : 3 < 4)
      cfg.warm3 (TowerArenaState.empty cfg.m) q) K2
  rw [remKleinPot_empty cfg 3,
      show cfg.m * (cfg.warm3 * kleinUnit cfg.L_f 4 + kleinMaxPotFrom cfg 3) + K2 =
        cfg.m * (cfg.warm3 * kleinUnit cfg.L_f 4 + cfg.warm2 * kleinUnit cfg.L_f 3 +
          (cfg.n1Outer * cfg.n1Inner) * kleinUnit cfg.L_f 2 + kleinMaxPotFrom cfg 3) by dsimp only [K2]; ring] at hw3
  refine paddedTickDom_bind3_4 hw3 fun w3 _ => ?_
  by_cases hb3 : w3.1 = true
  · simp only [hb3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hw2 := paddedTickDom_add_const
      (towerWarmupModel_paddedTickDom hV hm1 hparams (by decide : 1 ≤ 2) (by decide : 2 < 4)
        cfg.warm2 w3.2.1 w3.2.2) K1
    rw [show cfg.m * (cfg.warm2 * kleinUnit cfg.L_f 3 + remKleinPot cfg w3.2.1 3) + K1 =
          cfg.m * remKleinPot cfg w3.2.1 3 + K2 by dsimp only [K1, K2]; ring] at hw2
    refine paddedTickDom_bind3_4 hw2 fun w2 _ => ?_
    by_cases hb2 : w2.1 = true
    · simp only [hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hl1 := towerLvl1LoopModel_paddedTickDom hV hm1 hparams isShort (cfg.n1Outer * cfg.n1Inner) w2.2.1 w2.2.2
      rw [show cfg.m * ((cfg.n1Outer * cfg.n1Inner) * kleinUnit cfg.L_f 2 + remKleinPot cfg w2.2.1 3) =
            cfg.m * remKleinPot cfg w2.2.1 3 + K1 by dsimp only [K1]; ring] at hl1
      exact paddedTickDom_mono hl1 (fun _ => Nat.zero_le _) le_rfl
    · simp only [hb2, Bool.not_false, ↓reduceIte]
      exact paddedTickDom_mono (paddedTickDom_pure4 klein1DCondDomDist 2 none w2.2.1 w2.2.2 (fun _ => 0))
        (fun _ => le_rfl) (Nat.zero_le _)
  · simp only [hb3, Bool.not_false, ↓reduceIte]
    exact paddedTickDom_mono (paddedTickDom_pure4 klein1DCondDomDist 2 none w3.2.1 w3.2.2 (fun _ => 0))
      (fun _ => le_rfl) (Nat.zero_le _)

-- =====================================================================
-- Section 4: Compositional Fuel-Shift Coupling (`FuelShiftInvUpTo` / `FuelShiftInv`)
-- =====================================================================

/-- Restricted `lintegral` over outcomes consuming `≤ B` ticks (`q - r.2 ≤ B`). -/
noncomputable def fuelLintegral {α : Type} (comp : Nat → ProbComp (α × Nat)) (q B : Nat)
    (f : α → Nat → ℝ≥0∞) : ℝ≥0∞ :=
  @lintegral (α × Nat) ⊤ (@evalDist _ _ _ ⊤ (comp q))
    (fun r => if q - r.2 ≤ B then f r.1 (q - r.2) else 0)

theorem evalDist_bind_congr_support {α β : Type}
    {c : ProbComp α} {f g : α → ProbComp β}
    (h : ∀ x ∈ support c, @evalDist _ _ _ ⊤ (f x) = @evalDist _ _ _ ⊤ (g x)) :
    @evalDist _ _ _ ⊤ (c >>= f) = @evalDist _ _ _ ⊤ (c >>= g) := by
  let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace β := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete]
  ext s hs
  rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
      Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
  exact lintegral_congr_ae (evalDist.ae_of_forall_mem_support c _ MeasurableSet.of_discrete fun x hx => by dsimp only; rw [h x hx])

/-- Bounded-horizon fuel-shift invariance (`B ≤ Bmax`, margin `M`). -/
structure FuelShiftInvUpTo {α : Type} (comp : Nat → ProbComp (α × Nat)) (M Bmax : Nat) : Prop where
  q_le : ∀ q r, r ∈ support (comp q) → r.2 ≤ q
  shift : ∀ B, B ≤ Bmax → ∀ q1 q2, B + M ≤ q1 → B + M ≤ q2 →
    ∀ (f : α → Nat → ℝ≥0∞), fuelLintegral comp q1 B f = fuelLintegral comp q2 B f

/-- Unbounded-horizon fuel-shift invariance (margin `M`). -/
structure FuelShiftInv {α : Type} (comp : Nat → ProbComp (α × Nat)) (M : Nat) : Prop where
  q_le : ∀ q r, r ∈ support (comp q) → r.2 ≤ q
  shift : ∀ (B q1 q2 : Nat), B + M ≤ q1 → B + M ≤ q2 →
    ∀ (f : α → Nat → ℝ≥0∞), fuelLintegral comp q1 B f = fuelLintegral comp q2 B f

theorem fuelShiftInv_of_upTo {α : Type} {comp : Nat → ProbComp (α × Nat)} {M : Nat}
    (h : ∀ Bmax, FuelShiftInvUpTo comp M Bmax) : FuelShiftInv comp M :=
  ⟨(h 0).q_le, fun B q1 q2 hq1 hq2 f => (h B).shift B le_rfl q1 q2 hq1 hq2 f⟩

theorem fuelShiftInv_to_upTo {α : Type} {comp : Nat → ProbComp (α × Nat)} {M : Nat}
    (h : FuelShiftInv comp M) (Bmax : Nat) : FuelShiftInvUpTo comp M Bmax :=
  ⟨h.q_le, fun B _ q1 q2 hq1 hq2 f => h.shift B q1 q2 hq1 hq2 f⟩

theorem fuelLintegral_pure {α : Type} (a : α) (q B : Nat) (f : α → Nat → ℝ≥0∞) :
    fuelLintegral (fun qt => pure (a, qt)) q B f = f a 0 := by
  let _ : MeasurableSpace (α × Nat) := ⊤; have : DiscreteMeasurableSpace (α × Nat) := ⟨fun _ => trivial⟩
  dsimp only [fuelLintegral]; rw [evalDist_pure, lintegral_dirac' _ Measurable.of_discrete]
  simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte]

theorem fuelShiftInvUpTo_pure {α : Type} (a : α) (M Bmax : Nat) :
    FuelShiftInvUpTo (fun q => pure (a, q)) M Bmax :=
  ⟨fun _ _ hr => by simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl,
   fun _ _ _ _ _ _ _ => by rw [fuelLintegral_pure, fuelLintegral_pure]⟩

theorem fuelShiftInvUpTo_congr_evalDist {α : Type} {c1 : Nat → ProbComp (α × Nat)}
    (c2 : Nat → ProbComp (α × Nat)) {M Bmax : Nat}
    (hq1 : ∀ q r, r ∈ support (c1 q) → r.2 ≤ q)
    (heq : ∀ q, M ≤ q → @evalDist _ _ _ ⊤ (c1 q) = @evalDist _ _ _ ⊤ (c2 q))
    (h2 : FuelShiftInvUpTo c2 M Bmax) : FuelShiftInvUpTo c1 M Bmax :=
  ⟨hq1, fun B hB q1 q2 hq1' hq2' f => by
    dsimp only [fuelLintegral]; rw [heq q1 (by omega), heq q2 (by omega)]
    exact h2.shift B hB q1 q2 hq1' hq2' f⟩

theorem fuelShiftInvUpTo_bind_const {α β : Type} {M Bmax : Nat}
    {d : ProbComp α} {c : α → Nat → ProbComp (β × Nat)}
    (hc : ∀ a ∈ support d, FuelShiftInvUpTo (c a) M Bmax) :
    FuelShiftInvUpTo (fun q => do let a ← d; c a q) M Bmax := by
  refine ⟨fun q r hr => ?_, fun B hB q1 q2 hq1 hq2 f => ?_⟩
  · simp only [support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨a, ha, hr⟩; exact (hc a ha).q_le q r hr
  · let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace (β × Nat) := ⊤
    have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
    have : DiscreteMeasurableSpace (β × Nat) := ⟨fun _ => trivial⟩
    dsimp only [fuelLintegral]
    rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete,
        Measure.lintegral_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
        Measure.lintegral_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    exact lintegral_congr_ae (evalDist.ae_of_forall_mem_support d _ MeasurableSet.of_discrete fun a ha =>
      (hc a ha).shift B hB q1 q2 hq1 hq2 f)

/-- **Compositional Horizon-Aware Bind Rule (`fuelShiftInvUpTo_bind_min`):** -/
theorem fuelShiftInvUpTo_bind_min {α β : Type} {M Bmax : Nat}
    {c1 : Nat → ProbComp (α × Nat)} {c2 : α → Nat → ProbComp (β × Nat)}
    (d : α → Nat)
    (h1 : FuelShiftInvUpTo c1 M Bmax)
    (hq2 : ∀ a q r, r ∈ support (c2 a q) → r.2 ≤ q)
    (hmin : ∀ q r, r ∈ support (c1 q) → r.2 + d r.1 ≤ q)
    (h2 : ∀ a, d a ≤ Bmax → FuelShiftInvUpTo (c2 a) M (Bmax - d a)) :
    FuelShiftInvUpTo (fun q => do let r ← c1 q; c2 r.1 r.2) M Bmax := by
  refine ⟨fun q r hr => ?_, fun B hB q1 q2 hq1 hq2' f => ?_⟩
  · simp only [support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨r1, hr1, hr2⟩
    exact (hq2 r1.1 r1.2 r hr2).trans (h1.q_le q r1 hr1)
  · have hrew : ∀ q, B + M ≤ q →
        fuelLintegral (fun qt => do let r ← c1 qt; c2 r.1 r.2) q B f =
        fuelLintegral c1 q B (fun a t1 => fuelLintegral (c2 a) (B - t1 + M) (B - t1) (fun b t2 => f b (t1 + t2))) := by
      intro q hq
      let _ : MeasurableSpace (α × Nat) := ⊤; let _ : MeasurableSpace (β × Nat) := ⊤
      have : DiscreteMeasurableSpace (α × Nat) := ⟨fun _ => trivial⟩
      have : DiscreteMeasurableSpace (β × Nat) := ⟨fun _ => trivial⟩
      dsimp only [fuelLintegral]
      rw [evalDist_bind_of_discrete, Measure.lintegral_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      refine lintegral_congr_ae (evalDist.ae_of_forall_mem_support (c1 q) _ MeasurableSet.of_discrete fun r1 hr1 => ?_)
      have hr1_le := h1.q_le q r1 hr1; have hr1_d := hmin q r1 hr1
      by_cases ht1 : q - r1.2 ≤ B
      · simp only [ht1, ↓reduceIte]
        have hlt2 : (∫⁻ r2 : β × Nat, (if q - r2.2 ≤ B then f r2.1 (q - r2.2) else 0) ∂𝒟[c2 r1.1 r1.2]) =
            fuelLintegral (c2 r1.1) r1.2 (B - (q - r1.2)) (fun b t2 => f b ((q - r1.2) + t2)) := by
          dsimp only [fuelLintegral]
          refine lintegral_congr_ae (evalDist.ae_of_forall_mem_support (c2 r1.1 r1.2) _ MeasurableSet.of_discrete fun r2 hr2 => ?_)
          have := hq2 r1.1 r1.2 r2 hr2; dsimp only
          rw [show q - r2.2 = (q - r1.2) + (r1.2 - r2.2) by omega]
          by_cases hle : r1.2 - r2.2 ≤ B - (q - r1.2)
          · simp only [hle, show (q - r1.2) + (r1.2 - r2.2) ≤ B by omega, ↓reduceIte]
          · simp only [hle, show ¬((q - r1.2) + (r1.2 - r2.2) ≤ B) by omega, ↓reduceIte]
        rw [hlt2]
        exact (h2 r1.1 (by omega)).shift (B - (q - r1.2)) (by omega) r1.2 (B - (q - r1.2) + M) (by omega) le_rfl _
      · simp only [ht1, ↓reduceIte]
        refine (lintegral_congr_ae (evalDist.ae_of_forall_mem_support (c2 r1.1 r1.2) _ MeasurableSet.of_discrete fun r2 hr2 => ?_)).trans lintegral_zero
        have := hq2 r1.1 r1.2 r2 hr2; simp only [show ¬(q - r2.2 ≤ B) by omega, ↓reduceIte]
    rw [hrew q1 hq1, hrew q2 hq2']; exact h1.shift B hB q1 q2 hq1 hq2' _

theorem fuelShiftInvUpTo_bind {α β : Type} {M Bmax : Nat}
    {c1 : Nat → ProbComp (α × Nat)} {c2 : α → Nat → ProbComp (β × Nat)}
    (h1 : FuelShiftInvUpTo c1 M Bmax) (h2 : ∀ a, FuelShiftInvUpTo (c2 a) M Bmax) :
    FuelShiftInvUpTo (fun q => do let r ← c1 q; c2 r.1 r.2) M Bmax :=
  fuelShiftInvUpTo_bind_min (fun _ => 0) h1 (fun a => (h2 a).q_le)
    (fun q r hr => by have := h1.q_le q r hr; omega)
    (fun a _ => by simpa only [Nat.sub_zero] using h2 a)

theorem fuelShiftInvUpTo_cost {α : Type} {M c Bmax : Nat} (hcM : c ≤ M)
    {body : Nat → ProbComp (α × Nat)}
    (hbody : FuelShiftInvUpTo body M (Bmax - c)) :
    FuelShiftInvUpTo (fun q => body (q - c)) M Bmax := by
  refine ⟨fun q r hr => (hbody.q_le (q - c) r hr).trans (Nat.sub_le q c), fun B hB q1 q2 hq1 hq2 f => ?_⟩
  let _ : MeasurableSpace (α × Nat) := ⊤; have : DiscreteMeasurableSpace (α × Nat) := ⟨fun _ => trivial⟩
  by_cases hBc : B < c
  · have hz : ∀ q, B + M ≤ q → fuelLintegral (fun qt => body (qt - c)) q B f = 0 := fun q hq => by
      dsimp only [fuelLintegral]
      refine (lintegral_congr_ae (evalDist.ae_of_forall_mem_support (body (q - c)) _ MeasurableSet.of_discrete fun r hr => ?_)).trans lintegral_zero
      have := hbody.q_le (q - c) r hr; simp only [show ¬(q - r.2 ≤ B) by omega, ↓reduceIte]
    rw [hz q1 hq1, hz q2 hq2]
  · have hrew : ∀ q, B + M ≤ q → fuelLintegral (fun qt => body (qt - c)) q B f =
        fuelLintegral body (q - c) (B - c) (fun a t => f a (c + t)) := fun q hq => by
      dsimp only [fuelLintegral]
      refine lintegral_congr_ae (evalDist.ae_of_forall_mem_support (body (q - c)) _ MeasurableSet.of_discrete fun r hr => ?_)
      have := hbody.q_le (q - c) r hr; dsimp only
      rw [show q - r.2 = c + ((q - c) - r.2) by omega]
      by_cases hle : (q - c) - r.2 ≤ B - c
      · simp only [hle, show c + ((q - c) - r.2) ≤ B by omega, ↓reduceIte]
      · simp only [hle, show ¬(c + ((q - c) - r.2) ≤ B) by omega, ↓reduceIte]
    rw [hrew q1 hq1, hrew q2 hq2]
    exact hbody.shift (B - c) (by omega) (q1 - c) (q2 - c) (by omega) (by omega) _

theorem fuelShiftInv_pure {α : Type} (a : α) (M : Nat) : FuelShiftInv (fun q => pure (a, q)) M :=
  fuelShiftInv_of_upTo fun B => fuelShiftInvUpTo_pure a M B

theorem fuelShiftInv_bind {α β : Type} {M : Nat}
    {c1 : Nat → ProbComp (α × Nat)} {c2 : α → Nat → ProbComp (β × Nat)}
    (h1 : FuelShiftInv c1 M) (h2 : ∀ a, FuelShiftInv (c2 a) M) :
    FuelShiftInv (fun q => do let r ← c1 q; c2 r.1 r.2) M :=
  fuelShiftInv_of_upTo fun B => fuelShiftInvUpTo_bind (fuelShiftInv_to_upTo h1 B) (fun a => fuelShiftInv_to_upTo (h2 a) B)

theorem fuelShiftInv_bind_const {α β : Type} {M : Nat}
    {d : ProbComp α} {c : α → Nat → ProbComp (β × Nat)}
    (hc : ∀ a ∈ support d, FuelShiftInv (c a) M) :
    FuelShiftInv (fun q => do let a ← d; c a q) M :=
  fuelShiftInv_of_upTo fun B => fuelShiftInvUpTo_bind_const fun a ha => fuelShiftInv_to_upTo (hc a ha) B

private theorem fuelShiftInvUpTo_zero_of_minCost {α : Type} {comp : Nat → ProbComp (α × Nat)} {M c : Nat}
    (hc : 1 ≤ c) (hq : ∀ q r, r ∈ support (comp q) → r.2 ≤ q)
    (hmin : ∀ q, M ≤ q → ∀ r ∈ support (comp q), r.2 + c ≤ q) :
    FuelShiftInvUpTo comp M 0 :=
  ⟨hq, fun B hB q1 q2 hq1 hq2 f => by
    have hz : ∀ q, B + M ≤ q → fuelLintegral comp q B f = 0 := fun q hq' => by
      let _ : MeasurableSpace (α × Nat) := ⊤; have : DiscreteMeasurableSpace (α × Nat) := ⟨fun _ => trivial⟩
      dsimp only [fuelLintegral]
      refine (lintegral_congr_ae (evalDist.ae_of_forall_mem_support (comp q) _ MeasurableSet.of_discrete fun r hr => ?_)).trans lintegral_zero
      have := hmin q (by omega) r hr; simp only [show ¬(q - r.2 ≤ B) by omega, ↓reduceIte]
    rw [hz q1 hq1, hz q2 hq2]⟩

theorem klein1DBernE_fuelShiftInv (e : Nat) : FuelShiftInv (klein1DBernE e) 5 := by
  induction e with
  | zero => exact fuelShiftInv_pure (some true) 5
  | succ e ih =>
    refine fuelShiftInv_of_upTo fun B => ?_
    let body : Nat → ProbComp (Option Bool × Nat) := fun qt => do
      let uLo ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
      let uHi ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
      if uLo.toNat + uHi.toNat * 2 ^ 64 < INV_E_128 then klein1DBernE e qt else pure (some false, qt)
    refine fuelShiftInvUpTo_congr_evalDist (fun q => body (q - 1)) (klein1DBernE_q_le (e + 1)) (fun q hq => by
      conv_lhs => unfold klein1DBernE
      simp only [show ¬(q < 1) by omega, ↓reduceIte]; rfl) ?_
    exact fuelShiftInvUpTo_cost (body := body) (by decide : 1 ≤ 5) (fuelShiftInvUpTo_bind_const fun uLo _ =>
      fuelShiftInvUpTo_bind_const fun uHi _ => by
        split_ifs; · exact fuelShiftInv_to_upTo ih _
        · exact fuelShiftInvUpTo_pure (some false) 5 _)

theorem klein1DBernK_fuelShiftInv (k : Nat) : FuelShiftInv (klein1DBernK k) 5 := by
  refine fuelShiftInv_of_upTo fun B => ?_
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    let body : Nat → ProbComp (Option Bool × Nat) := fun qt => do
      let u2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
      if kleinBernKLim k ≤ u2.toNat then klein1DBernK k qt
      else if u2.toNat % k = 0 then pure (some true, qt) else pure (some false, qt)
    refine fuelShiftInvUpTo_congr_evalDist (fun q => body (q - 2)) (klein1DBernK_q_le k) (fun q hq => by
      conv_lhs => unfold klein1DBernK
      simp only [show ¬(q < 2) by omega, ↓reduceDIte]; rfl) ?_
    refine fuelShiftInvUpTo_cost (body := body) (by decide : 2 ≤ 5) (fuelShiftInvUpTo_bind_const fun u2 _ => ?_)
    split_ifs
    · by_cases hB2 : B < 2
      · rw [show B - 2 = 0 by omega]
        exact fuelShiftInvUpTo_zero_of_minCost (c := 2) (by decide) (klein1DBernK_q_le k) (fun q hq r hr => by
          unfold klein1DBernK at hr; simp only [show ¬(q < 2) by omega, ↓reduceDIte, support_bind, Set.mem_iUnion] at hr
          rcases hr with ⟨u, _, hr⟩; split_ifs at hr
          · have := klein1DBernK_q_le k (q - 2) r hr; omega
          · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; omega
          · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; omega)
      · exact ih (B - 2) (by omega)
    · exact fuelShiftInvUpTo_pure (some true) 5 _
    · exact fuelShiftInvUpTo_pure (some false) 5 _

private theorem klein1DVN_min1 (p_frac : Nat) :
    ∀ k q, 5 ≤ q → ∀ r ∈ support (klein1DVN p_frac k q), r.2 + 1 ≤ q := fun k q hq r hr => by
  unfold klein1DVN at hr; simp only [show ¬(q < 1) by omega, ↓reduceDIte, support_bind, Set.mem_iUnion] at hr
  rcases hr with ⟨u1, _, hr⟩
  by_cases hu1 : p_frac ≤ u1.toNat
  · simp only [hu1, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; omega
  · simp only [hu1, ↓reduceIte] at hr
    by_cases hk1 : k = 1
    · simp only [hk1, ↓reduceIte] at hr; have := klein1DVN_q_le p_frac (q - 1) 2 r hr; omega
    · simp only [hk1, ↓reduceIte] at hr
      by_cases hk2 : k = 2
      · simp only [hk2, ↓reduceIte, support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨u2, _, hr⟩
        split_ifs at hr
        · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; omega
        · have := klein1DVN_q_le p_frac (q - 1) 3 r hr; omega
      · simp only [hk2, ↓reduceIte] at hr
        by_cases hk64 : 64 ≤ k
        · simp only [hk64, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; omega
        · simp only [hk64, ↓reduceIte, support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨res, hres, hr⟩
          have hle := klein1DBernK_q_le k (q - 1) res hres
          cases h1 : res.1 with
          | none => rw [h1] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; omega
          | some b =>
            rw [h1] at hr; cases b with
            | false => simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; omega
            | true => have := klein1DVN_q_le p_frac (min res.2 (q - 1)) (k + 1) r hr; omega

theorem klein1DVN_fuelShiftInv (p_frac : Nat) : ∀ k, FuelShiftInv (klein1DVN p_frac k) 5 := by
  have hall : ∀ B k, FuelShiftInvUpTo (klein1DVN p_frac k) 5 B := by
    intro B; induction B using Nat.strong_induction_on with
    | ind B ih =>
      intro k
      by_cases hB0 : B = 0
      · subst hB0; exact fuelShiftInvUpTo_zero_of_minCost le_rfl (fun q r hr => klein1DVN_q_le p_frac q k r hr) (klein1DVN_min1 p_frac k)
      · let body : Nat → ProbComp (Option Bool × Nat) := fun qt => do
          let u1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
          if p_frac ≤ u1.toNat then pure (some (decide (k % 2 = 1)), qt)
          else if k = 1 then klein1DVN p_frac 2 qt
          else if k = 2 then do
            let u2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
            if u2.toNat % 2 = 1 then pure (some false, qt) else klein1DVN p_frac 3 qt
          else if 64 ≤ k then pure (some false, qt)
          else do
            let res ← klein1DBernK k qt
            match res.1 with
            | none => pure (none, res.2)
            | some false => pure (some (decide (k % 2 = 1)), res.2)
            | some true => klein1DVN p_frac (k + 1) res.2
        have hbody : ∀ q, 5 ≤ q → @evalDist _ _ _ ⊤ (klein1DVN p_frac k q) = @evalDist _ _ _ ⊤ (body (q - 1)) := fun q hq => by
          unfold klein1DVN; simp only [show ¬(q < 1) by omega, ↓reduceDIte]
          refine evalDist_bind_congr_support fun u1 _ => ?_
          by_cases hu1 : p_frac ≤ u1.toNat
          · simp only [hu1, ↓reduceIte]
          · simp only [hu1, ↓reduceIte]
            by_cases hk1 : k = 1; · simp only [hk1, ↓reduceIte]
            · simp only [hk1, ↓reduceIte]
              by_cases hk2 : k = 2; · simp only [hk2, ↓reduceIte]
              · simp only [hk2, ↓reduceIte]
                by_cases hk64 : 64 ≤ k; · simp only [hk64, ↓reduceIte]
                · simp only [hk64, ↓reduceIte]
                  refine evalDist_bind_congr_support fun res hres => ?_
                  have hle := klein1DBernK_q_le k (q - 1) res hres
                  cases res.1 with
                  | none => rfl
                  | some b => cases b with | false => rfl | true => rw [Nat.min_eq_left hle]
        refine fuelShiftInvUpTo_congr_evalDist (fun q => body (q - 1)) (fun q r hr => klein1DVN_q_le p_frac q k r hr) hbody ?_
        refine fuelShiftInvUpTo_cost (body := body) (by decide : 1 ≤ 5) (fuelShiftInvUpTo_bind_const fun u1 _ => ?_)
        split_ifs
        · exact fuelShiftInvUpTo_pure _ 5 _
        · exact ih (B - 1) (by omega) 2
        · refine fuelShiftInvUpTo_bind_const fun u2 _ => ?_
          split_ifs; · exact fuelShiftInvUpTo_pure _ 5 _
          · exact ih (B - 1) (by omega) 3
        · exact fuelShiftInvUpTo_pure _ 5 _
        · refine fuelShiftInvUpTo_bind (c2 := fun o qt => match o with
            | none => pure (none, qt) | some false => pure (some (decide (k % 2 = 1)), qt)
            | some true => klein1DVN p_frac (k + 1) qt)
            (fuelShiftInv_to_upTo (klein1DBernK_fuelShiftInv k) (B - 1)) fun o => ?_
          cases o with
          | none => exact fuelShiftInvUpTo_pure none 5 _
          | some b => cases b with
            | false => exact fuelShiftInvUpTo_pure _ 5 _
            | true => exact ih (B - 1) (by omega) (k + 1)
  exact fun k => fuelShiftInv_of_upTo fun B => hall B k

private theorem klein1DModel_min5 (p : KleinCoordParam) (c_fp : Nat) (z_base : Int) :
    ∀ q, 5 ≤ q → ∀ r ∈ support (klein1DModel p c_fp z_base q), r.2 + 5 ≤ q := fun q hq r hr => by
  unfold klein1DModel at hr; simp only [show ¬(q < 5) by omega, ↓reduceDIte, support_bind, Set.mem_iUnion] at hr
  rcases hr with ⟨w0, _, hr⟩
  by_cases hw0 : w0.toNat % 2 ^ 24 = 0
  · simp only [hw0, ↓reduceIte] at hr; have := (klein1DModel_support p c_fp z_base (q - 5) r hr).1; omega
  · simp only [hw0, ↓reduceIte, support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨w2, _, hr⟩
    set prop := kleinProposalEval p c_fp z_base w0 w2
    by_cases he : 96 ≤ prop.eInt
    · simp only [he, ↓reduceIte] at hr; have := (klein1DModel_support p c_fp z_base (q - 5) r hr).1; omega
    · simp only [he, ↓reduceIte, support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨re, hre, hr⟩
      have hre_le := klein1DBernE_q_le prop.eInt (q - 5) re hre
      cases h1 : re.1 with
      | none => rw [h1] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; omega
      | some b =>
        rw [h1] at hr; cases b with
        | false => have := (klein1DModel_support p c_fp z_base _ r hr).1; omega
        | true =>
          simp only [support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨rvn, hrvn, hr⟩
          have hrvn_le := klein1DVN_q_le prop.pFrac _ 1 rvn hrvn
          cases h2 : rvn.1 with
          | none => rw [h2] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; omega
          | some bvn =>
            rw [h2] at hr; cases bvn with
            | false => have := (klein1DModel_support p c_fp z_base _ r hr).1; omega
            | true => split_ifs at hr <;> (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; omega)

theorem klein1DModel_fuelShiftInv (p : KleinCoordParam) (c_fp : Nat) (z_base : Int) :
    FuelShiftInv (klein1DModel p c_fp z_base) 5 := by
  refine fuelShiftInv_of_upTo fun B => ?_
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    by_cases hB5 : B < 5
    · exact ⟨fun q r hr => (klein1DModel_support p c_fp z_base q r hr).1, fun B' hB' q1 q2 hq1 hq2 f => by
        have hz : ∀ q, B' + 5 ≤ q → fuelLintegral (klein1DModel p c_fp z_base) q B' f = 0 := fun q hq => by
          let _ : MeasurableSpace (Option Int × Nat) := ⊤; have : DiscreteMeasurableSpace (Option Int × Nat) := ⟨fun _ => trivial⟩
          dsimp only [fuelLintegral]
          refine (lintegral_congr_ae (evalDist.ae_of_forall_mem_support (klein1DModel p c_fp z_base q) _ MeasurableSet.of_discrete fun r hr => ?_)).trans lintegral_zero
          have := klein1DModel_min5 p c_fp z_base q (by omega) r hr; simp only [show ¬(q - r.2 ≤ B') by omega, ↓reduceIte]
        rw [hz q1 hq1, hz q2 hq2]⟩
    · let body : Nat → ProbComp (Option Int × Nat) := fun qt => do
        let w0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
        if w0.toNat % 2 ^ 24 = 0 then klein1DModel p c_fp z_base qt
        else do
          let w2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
          let prop := kleinProposalEval p c_fp z_base w0 w2
          if 96 ≤ prop.eInt then klein1DModel p c_fp z_base qt
          else do
            let re ← klein1DBernE prop.eInt qt
            match re.1 with
            | none => pure (none, re.2)
            | some false => klein1DModel p c_fp z_base re.2
            | some true => do
              let rvn ← klein1DVN prop.pFrac 1 re.2
              match rvn.1 with
              | none => pure (none, rvn.2)
              | some false => klein1DModel p c_fp z_base rvn.2
              | some true =>
                if -(2 ^ 56 : Int) ≤ prop.zCand ∧ prop.zCand < 2 ^ 56 then pure (some prop.zCand, rvn.2)
                else pure (none, rvn.2)
      have hbody : ∀ q, 5 ≤ q → @evalDist _ _ _ ⊤ (klein1DModel p c_fp z_base q) = @evalDist _ _ _ ⊤ (body (q - 5)) := fun q hq => by
        unfold klein1DModel; simp only [show ¬(q < 5) by omega, ↓reduceDIte]
        refine evalDist_bind_congr_support fun w0 _ => ?_
        by_cases hw0 : w0.toNat % 2 ^ 24 = 0
        · simp only [hw0, ↓reduceIte]
        · simp only [hw0, ↓reduceIte]
          refine evalDist_bind_congr_support fun w2 _ => ?_
          set prop := kleinProposalEval p c_fp z_base w0 w2
          by_cases he : 96 ≤ prop.eInt
          · simp only [he, ↓reduceIte]
          · simp only [he, ↓reduceIte]
            refine evalDist_bind_congr_support fun re hre => ?_
            have hre_le := klein1DBernE_q_le prop.eInt (q - 5) re hre
            cases re.1 with
            | none => rfl
            | some b => cases b with
              | false => rw [Nat.min_eq_left hre_le]
              | true =>
                rw [Nat.min_eq_left hre_le]
                refine evalDist_bind_congr_support fun rvn hrvn => ?_
                have hrvn_le := klein1DVN_q_le prop.pFrac re.2 1 rvn hrvn
                cases rvn.1 with
                | none => rfl
                | some bvn => cases bvn with
                  | false => rw [show min rvn.2 (q - 5) = rvn.2 by omega]
                  | true => rfl
      refine fuelShiftInvUpTo_congr_evalDist (fun q => body (q - 5))
        (fun q r hr => (klein1DModel_support p c_fp z_base q r hr).1) hbody ?_
      refine fuelShiftInvUpTo_cost (body := body) (by decide : 5 ≤ 5) (fuelShiftInvUpTo_bind_const fun w0 _ => ?_)
      by_cases hw0 : w0.toNat % 2 ^ 24 = 0
      · simp only [hw0, ↓reduceIte]; exact ih (B - 5) (by omega)
      · simp only [hw0, ↓reduceIte]; refine fuelShiftInvUpTo_bind_const fun w2 _ => ?_
        set prop := kleinProposalEval p c_fp z_base w0 w2
        by_cases he : 96 ≤ prop.eInt
        · simp only [he, ↓reduceIte]; exact ih (B - 5) (by omega)
        · simp only [he, ↓reduceIte]
          refine fuelShiftInvUpTo_bind (c2 := fun o1 qt => match o1 with
            | none => pure (none, qt) | some false => klein1DModel p c_fp z_base qt
            | some true => do
              let rvn ← klein1DVN prop.pFrac 1 qt
              match rvn.1 with
              | none => pure (none, rvn.2) | some false => klein1DModel p c_fp z_base rvn.2
              | some true => if -(2 ^ 56 : Int) ≤ prop.zCand ∧ prop.zCand < 2 ^ 56 then pure (some prop.zCand, rvn.2) else pure (none, rvn.2))
            (fuelShiftInv_to_upTo (klein1DBernE_fuelShiftInv prop.eInt) (B - 5)) fun o1 => ?_
          cases o1 with
          | none => exact fuelShiftInvUpTo_pure none 5 _
          | some b1 => cases b1 with
            | false => exact ih (B - 5) (by omega)
            | true =>
              refine fuelShiftInvUpTo_bind (c2 := fun o2 qt => match o2 with
                | none => pure (none, qt) | some false => klein1DModel p c_fp z_base qt
                | some true => if -(2 ^ 56 : Int) ≤ prop.zCand ∧ prop.zCand < 2 ^ 56 then pure (some prop.zCand, qt) else pure (none, qt))
                (fuelShiftInv_to_upTo (klein1DVN_fuelShiftInv prop.pFrac 1) (B - 5)) fun o2 => ?_
              cases o2 with
              | none => exact fuelShiftInvUpTo_pure none 5 _
              | some b2 => cases b2 with
                | false => exact ih (B - 5) (by omega)
                | true => split_ifs <;> exact fuelShiftInvUpTo_pure _ 5 _

theorem kleinNDCoordLoop_fuelShiftInv {m : Nat} (M : Nat → Nat → Int)
    (params : Nat → KleinCoordParam) :
    ∀ rem zSuff, FuelShiftInv (kleinNDCoordLoop m M params rem zSuff) 5 := by
  intro rem; induction rem with
  | zero => intro zSuff; exact fuelShiftInv_pure (some zSuff) 5
  | succ rem ih =>
    intro zSuff
    refine fuelShiftInv_bind (c2 := fun o qt => match o with
      | none => pure (none, qt) | some zj => kleinNDCoordLoop m M params rem (zj :: zSuff) qt)
      (klein1DModel_fuelShiftInv (params rem) _ _) fun o => ?_
    cases o with | none => exact fuelShiftInv_pure none 5 | some zj => exact ih (zj :: zSuff)

theorem kleinNDModel_fuelShiftInv {m shift : Nat} (M : Nat → Nat → Int)
    (params : Nat → KleinCoordParam) :
    FuelShiftInv (kleinNDModel m M params shift) 5 := by
  refine fuelShiftInv_bind (c2 := fun o qt => match o with
    | none => pure (none, qt) | some zs => pure (some (zs.map (fun z => z * (2 ^ shift : ℤ))), qt))
    (kleinNDCoordLoop_fuelShiftInv M params m []) fun o => ?_
  cases o with | none => exact fuelShiftInv_pure none 5 | some zs => exact fuelShiftInv_pure _ 5

theorem towerSampleModel_fuelShiftInv {cfg : TowerConfig} {sb : Nat} (hV : cfg.Valid sb)
    (hm1 : 1 ≤ cfg.m) :
    ∀ (lvl : Nat) (arena : TowerArenaState cfg.m),
      FuelShiftInv (fun q => reTick3 <$> towerSampleModel cfg hm1 lvl arena q) 5 := by
  have hq_all : ∀ l ar q r, r ∈ support (reTick3 <$> towerSampleModel cfg hm1 l ar q) → r.2 ≤ q := fun l ar q r hr => by
    rw [support_map] at hr; rcases hr with ⟨r0, hr0, rfl⟩; exact (towerSampleModel_q_decr hV hm1 l ar q r0 hr0).1
  have hall : ∀ (lvl : Nat) (B : Nat) (arena : TowerArenaState cfg.m),
      FuelShiftInvUpTo (fun q => reTick3 <$> towerSampleModel cfg hm1 lvl arena q) 5 B := by
    intro lvl B arena
    induction hpair : (cfg.L_f + 1 - lvl, B) using WellFounded.induction
        (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf) generalizing lvl arena B with
    | h p ih =>
      by_cases htop : cfg.L_f < lvl
      · let cTop : Nat → ProbComp ((Option (Fin cfg.m → Int) × TowerArenaState cfg.m) × Nat) := fun q => do
          let r ← kleinNDModel cfg.m cfg.M_klein cfg.params_klein cfg.topShift q
          match r.1 with
          | none => pure ((none, arena), r.2)
          | some ws => pure ((some (fun j : Fin cfg.m => ws.getD j.val 0), arena), r.2)
        refine fuelShiftInvUpTo_congr_evalDist cTop (hq_all lvl arena) (fun q _ => by
          unfold towerSampleModel; simp only [htop, ↓reduceDIte, map_bind]
          refine evalDist_bind_congr_support fun r _ => ?_
          rcases r with ⟨o, q'⟩; cases o <;> (rw [map_pure]; rfl)) ?_
        refine fuelShiftInvUpTo_bind (c2 := fun o q' => match o with
          | none => pure ((none, arena), q')
          | some ws => pure ((some (fun j : Fin cfg.m => ws.getD j.val 0), arena), q'))
          (fuelShiftInv_to_upTo (kleinNDModel_fuelShiftInv cfg.M_klein cfg.params_klein) B) fun o => ?_
        cases o with
        | none => exact fuelShiftInvUpTo_pure (none, arena) 5 B
        | some ws => exact fuelShiftInvUpTo_pure (some (fun j : Fin cfg.m => ws.getD j.val 0), arena) 5 B
      · by_cases h3 : 3 ≤ lvl
        · have hsub : FuelShiftInvUpTo (fun q => reTick3 <$> towerSampleModel cfg hm1 (lvl + 1) arena q) 5 B :=
            ih (cfg.L_f + 1 - (lvl + 1), B)
              (by rw [← hpair]; exact Prod.Lex.left _ _ (show cfg.L_f + 1 - (lvl + 1) < cfg.L_f + 1 - lvl by omega))
              (lvl + 1) B arena rfl
          let c1s : Nat → ProbComp ((Option (Fin cfg.m → Int) × TowerArenaState cfg.m) × Nat) := fun q => do
            let r1 ← reTick3 <$> towerSampleModel cfg hm1 (lvl + 1) arena q
            match r1.1.1 with
            | none => pure ((none, r1.1.2), r1.2)
            | some w =>
              let c := towerCoset cfg lvl w
              match r1.1.2.oneSlot lvl c with
              | some wOld => pure ((some (fun j => (w j + wOld j) / 2), r1.1.2.setOneSlot lvl c none), r1.2)
              | none =>
                if towerStoreCheck cfg lvl w then
                  reTick3 <$> towerSampleModel cfg hm1 lvl (r1.1.2.setOneSlot lvl c (some w)) r1.2
                else pure ((none, r1.1.2), r1.2)
          refine fuelShiftInvUpTo_congr_evalDist c1s (hq_all lvl arena) (fun q _ => by
            conv_lhs => unfold towerSampleModel; simp only [htop, h3, ↓reduceDIte, map_bind]
            conv_rhs => dsimp only [c1s]; rw [bind_map_left]
            refine evalDist_bind_congr_support fun r0 hr0 => ?_
            have hdecr := towerSampleModel_q_decr hV hm1 (lvl + 1) arena q r0 hr0
            rcases r0 with ⟨o, ar1, q1⟩; cases o with
            | none => rw [map_pure]; rfl
            | some w =>
              have hlt : q1 < q := by have := hdecr.2 rfl; dsimp only at this; omega
              dsimp only [reTick3]
              cases ar1.oneSlot lvl (towerCoset cfg lvl w) with
              | some wOld => rw [map_pure]; rfl
              | none =>
                by_cases hst : towerStoreCheck cfg lvl w = true
                · simp only [hst, hlt, ↓reduceIte, ↓reduceDIte]
                · simp only [hst, Bool.false_eq_true, ↓reduceIte, map_pure]; rfl) ?_
          refine fuelShiftInvUpTo_bind_min (c2 := fun r1 q1 => match r1.1 with
              | none => pure ((none, r1.2), q1)
              | some w =>
                let c := towerCoset cfg lvl w
                match r1.2.oneSlot lvl c with
                | some wOld => pure ((some (fun j => (w j + wOld j) / 2), r1.2.setOneSlot lvl c none), q1)
                | none =>
                  if towerStoreCheck cfg lvl w then
                    reTick3 <$> towerSampleModel cfg hm1 lvl (r1.2.setOneSlot lvl c (some w)) q1
                  else pure ((none, r1.2), q1))
            (d := fun r1 => if r1.1.isSome then 1 else 0) hsub
            (fun r1 q r hr => by
              rcases r1 with ⟨o, ar1⟩; cases o with
              | none => simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl
              | some w =>
                dsimp only at hr
                cases hslot : ar1.oneSlot lvl (towerCoset cfg lvl w) with
                | some wOld => rw [hslot] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl
                | none =>
                  rw [hslot] at hr; split_ifs at hr
                  · exact hq_all lvl _ q r hr
                  · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl)
            (fun q r hr => by
              rw [support_map] at hr; rcases hr with ⟨r0, hr0, rfl⟩
              have hd := towerSampleModel_q_decr hV hm1 (lvl + 1) arena q r0 hr0
              dsimp only [reTick3]
              by_cases hs : r0.1.isSome = true
              · simp only [hs, ↓reduceIte]; have := hd.2 hs; omega
              · simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hd.1) fun r1 hd => ?_
          rcases r1 with ⟨o, ar1⟩; cases o with
          | none => exact fuelShiftInvUpTo_pure (none, ar1) 5 _
          | some w =>
            simp only [Option.isSome_some, ↓reduceIte] at hd ⊢
            cases ar1.oneSlot lvl (towerCoset cfg lvl w) with
            | some wOld => exact fuelShiftInvUpTo_pure _ 5 _
            | none =>
              split_ifs
              · exact ih (cfg.L_f + 1 - lvl, B - 1) (by rw [← hpair]; exact Prod.Lex.right _ (show B - 1 < B by omega)) lvl (B - 1) _ rfl
              · exact fuelShiftInvUpTo_pure (none, ar1) 5 _
        · have hsub : ∀ ar, FuelShiftInvUpTo (fun q => reTick3 <$> towerSampleModel cfg hm1 (lvl + 1) ar q) 5 B := fun ar =>
            ih (cfg.L_f + 1 - (lvl + 1), B)
              (by rw [← hpair]; exact Prod.Lex.left _ _ (show cfg.L_f + 1 - (lvl + 1) < cfg.L_f + 1 - lvl by omega))
              (lvl + 1) B ar rfl
          let sup : TowerArenaState cfg.m → Nat → ProbComp (Bool × TowerArenaState cfg.m × Nat) := fun ar q => do
            let r ← towerSampleModel cfg hm1 (lvl + 1) ar q
            match r.1 with
            | none => pure (false, r.2.1, r.2.2)
            | some w =>
              if (r.2.1.fifo lvl (towerCoset cfg lvl w)).length < cfg.fifoCap then
                if towerStoreCheck cfg lvl w then
                  pure (true, r.2.1.setFifo lvl (towerCoset cfg lvl w) (r.2.1.fifo lvl (towerCoset cfg lvl w) ++ [w]), r.2.2)
                else pure (false, r.2.1, r.2.2)
              else pure (true, r.2.1, r.2.2)
          have hsup : ∀ ar, FuelShiftInvUpTo (fun q => reTick3 <$> sup ar q) 5 B := fun ar => by
            have hEq : ∀ q, (reTick3 <$> sup ar q) =
                (do let r ← reTick3 <$> towerSampleModel cfg hm1 (lvl + 1) ar q
                    match r.1.1 with
                    | none => pure ((false, r.1.2), r.2)
                    | some w =>
                      if (r.1.2.fifo lvl (towerCoset cfg lvl w)).length < cfg.fifoCap then
                        if towerStoreCheck cfg lvl w then
                          pure ((true, r.1.2.setFifo lvl (towerCoset cfg lvl w) (r.1.2.fifo lvl (towerCoset cfg lvl w) ++ [w])), r.2)
                        else pure ((false, r.1.2), r.2)
                      else pure ((true, r.1.2), r.2)) := fun q => by
              dsimp only [sup]; rw [map_bind, bind_map_left]; congr 1; funext r; rcases r with ⟨o, ar1, q1⟩; cases o with
              | none => rw [map_pure]; rfl
              | some w =>
                dsimp only [reTick3]
                by_cases h1 : (ar1.fifo lvl (towerCoset cfg lvl w)).length < cfg.fifoCap
                · by_cases h2 : towerStoreCheck cfg lvl w = true <;> (simp only [h1, h2, ↓reduceIte, map_pure]; rfl)
                · simp only [h1, ↓reduceIte, map_pure]; rfl
            simp_rw [hEq]
            refine fuelShiftInvUpTo_bind (c2 := fun r1 q1 => match r1.1 with
              | none => pure ((false, r1.2), q1)
              | some w =>
                if (r1.2.fifo lvl (towerCoset cfg lvl w)).length < cfg.fifoCap then
                  if towerStoreCheck cfg lvl w then
                    pure ((true, r1.2.setFifo lvl (towerCoset cfg lvl w) (r1.2.fifo lvl (towerCoset cfg lvl w) ++ [w])), q1)
                  else pure ((false, r1.2), q1)
                else pure ((true, r1.2), q1)) (hsub ar) fun r1 => ?_
            rcases r1 with ⟨o, ar1⟩; cases o with
            | none => exact fuelShiftInvUpTo_pure (false, ar1) 5 B
            | some w => dsimp only; split_ifs <;> exact fuelShiftInvUpTo_pure _ 5 B
          let cFifo : Nat → ProbComp ((Option (Fin cfg.m → Int) × TowerArenaState cfg.m) × Nat) := fun q => do
            let s1 ← reTick3 <$> sup arena q
            if !s1.1.1 then pure ((none, s1.1.2), s1.2)
            else do
              let s2 ← reTick3 <$> sup s1.1.2 s1.2
              if !s2.1.1 then pure ((none, s2.1.2), s2.2)
              else do
                let dem ← reTick3 <$> towerSampleModel cfg hm1 (lvl + 1) s2.1.2 s2.2
                match dem.1.1 with
                | none => pure ((none, dem.1.2), dem.2)
                | some w =>
                  match dem.1.2.fifo lvl (towerCoset cfg lvl w) with
                  | [] => pure ((none, dem.1.2), dem.2)
                  | wOld :: rest => pure ((some (fun j => (w j + wOld j) / 2), dem.1.2.setFifo lvl (towerCoset cfg lvl w) rest), dem.2)
          refine fuelShiftInvUpTo_congr_evalDist cFifo (hq_all lvl arena) (fun q _ => by
            conv_lhs => unfold towerSampleModel; simp only [htop, h3, ↓reduceDIte, map_bind]
            conv_rhs => dsimp only [cFifo, sup]; rw [bind_map_left]
            refine evalDist_bind_congr_support fun s1 _ => ?_
            rcases s1 with ⟨b1, ar1, q1⟩; cases b1 with
            | false => simp only [reTick3, Bool.not_false, ↓reduceIte, map_pure]
            | true =>
              simp only [reTick3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              conv_lhs => rw [map_bind]
              conv_rhs => rw [bind_map_left]
              refine evalDist_bind_congr_support fun s2 _ => ?_
              rcases s2 with ⟨b2, ar2, q2⟩; cases b2 with
              | false => simp only [reTick3, Bool.not_false, ↓reduceIte, map_pure]
              | true =>
                simp only [reTick3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                conv_lhs => rw [map_bind]
                conv_rhs => rw [bind_map_left]
                refine evalDist_bind_congr_support fun dem _ => ?_
                rcases dem with ⟨o, ar3, q3⟩; cases o with
                | none => rw [map_pure]; rfl
                | some w => dsimp only [reTick3]; cases ar3.fifo lvl (towerCoset cfg lvl w) <;> (rw [map_pure]; rfl)) ?_
          refine fuelShiftInvUpTo_bind (c2 := fun s1 q1 => if !s1.1 then pure ((none, s1.2), q1) else do
              let s2 ← reTick3 <$> sup s1.2 q1
              if !s2.1.1 then pure ((none, s2.1.2), s2.2)
              else do
                let dem ← reTick3 <$> towerSampleModel cfg hm1 (lvl + 1) s2.1.2 s2.2
                match dem.1.1 with
                | none => pure ((none, dem.1.2), dem.2)
                | some w =>
                  match dem.1.2.fifo lvl (towerCoset cfg lvl w) with
                  | [] => pure ((none, dem.1.2), dem.2)
                  | wOld :: rest => pure ((some (fun j => (w j + wOld j) / 2), dem.1.2.setFifo lvl (towerCoset cfg lvl w) rest), dem.2))
            (hsup arena) fun s1 => ?_
          split_ifs
          · exact fuelShiftInvUpTo_pure (none, s1.2) 5 B
          · refine fuelShiftInvUpTo_bind (c2 := fun s2 q2 => if !s2.1 then pure ((none, s2.2), q2) else do
                let dem ← reTick3 <$> towerSampleModel cfg hm1 (lvl + 1) s2.2 q2
                match dem.1.1 with
                | none => pure ((none, dem.1.2), dem.2)
                | some w =>
                  match dem.1.2.fifo lvl (towerCoset cfg lvl w) with
                  | [] => pure ((none, dem.1.2), dem.2)
                  | wOld :: rest => pure ((some (fun j => (w j + wOld j) / 2), dem.1.2.setFifo lvl (towerCoset cfg lvl w) rest), dem.2))
              (hsup s1.2) fun s2 => ?_
            split_ifs
            · exact fuelShiftInvUpTo_pure (none, s2.2) 5 B
            · refine fuelShiftInvUpTo_bind (c2 := fun dem q3 => match dem.1 with
                | none => pure ((none, dem.2), q3)
                | some w => match dem.2.fifo lvl (towerCoset cfg lvl w) with
                  | [] => pure ((none, dem.2), q3)
                  | wOld :: rest => pure ((some (fun j => (w j + wOld j) / 2), dem.2.setFifo lvl (towerCoset cfg lvl w) rest), q3))
                (hsub s2.2) fun dem => ?_
              rcases dem with ⟨o, ar3⟩; cases o with
              | none => exact fuelShiftInvUpTo_pure (none, ar3) 5 B
              | some w => dsimp only; cases ar3.fifo lvl (towerCoset cfg lvl w) <;> exact fuelShiftInvUpTo_pure _ 5 B
  exact fun lvl arena => fuelShiftInv_of_upTo fun B => hall lvl B arena

theorem towerSupplyOneModel_fuelShiftInv {cfg : TowerConfig} {sb : Nat} (hV : cfg.Valid sb)
    (hm1 : 1 ≤ cfg.m) (lvl : Nat) (arena : TowerArenaState cfg.m) :
    FuelShiftInv (fun q => reTick3 <$> towerSupplyOneModel cfg hm1 lvl arena q) 5 := by
  have hEq : ∀ q, (reTick3 <$> towerSupplyOneModel cfg hm1 lvl arena q) =
      (do let r ← reTick3 <$> towerSampleModel cfg hm1 (lvl + 1) arena q
          match r.1.1 with
          | none => pure ((false, r.1.2), r.2)
          | some w =>
            if (r.1.2.fifo lvl (towerCoset cfg lvl w)).length < cfg.fifoCap then
              if towerStoreCheck cfg lvl w then
                pure ((true, r.1.2.setFifo lvl (towerCoset cfg lvl w) (r.1.2.fifo lvl (towerCoset cfg lvl w) ++ [w])), r.2)
              else pure ((false, r.1.2), r.2)
            else pure ((true, r.1.2), r.2)) := fun q => by
    unfold towerSupplyOneModel; rw [map_bind, bind_map_left]; congr 1; funext r
    rcases r with ⟨o, ar1, q1⟩; cases o with
    | none => rw [map_pure]; rfl
    | some w =>
      dsimp only [reTick3]
      by_cases h1 : (ar1.fifo lvl (towerCoset cfg lvl w)).length < cfg.fifoCap
      · by_cases h2 : towerStoreCheck cfg lvl w = true <;> (simp only [h1, h2, ↓reduceIte, map_pure]; rfl)
      · simp only [h1, ↓reduceIte, map_pure]; rfl
  simp_rw [hEq]
  refine fuelShiftInv_bind (c2 := fun r q1 => match r.1 with
    | none => pure ((false, r.2), q1)
    | some w =>
      if (r.2.fifo lvl (towerCoset cfg lvl w)).length < cfg.fifoCap then
        if towerStoreCheck cfg lvl w then
          pure ((true, r.2.setFifo lvl (towerCoset cfg lvl w) (r.2.fifo lvl (towerCoset cfg lvl w) ++ [w])), q1)
        else pure ((false, r.2), q1)
      else pure ((true, r.2), q1))
    (towerSampleModel_fuelShiftInv hV hm1 (lvl + 1) arena) fun r => ?_
  rcases r with ⟨o, ar1⟩; cases o with
  | none => exact fuelShiftInv_pure (false, ar1) 5
  | some w => dsimp only; split_ifs <;> exact fuelShiftInv_pure _ 5

theorem towerWarmupModel_fuelShiftInv {cfg : TowerConfig} {sb : Nat} (hV : cfg.Valid sb)
    (hm1 : 1 ≤ cfg.m) (lvl : Nat) :
    ∀ cnt arena, FuelShiftInv (fun q => reTick3 <$> towerWarmupModel cfg hm1 lvl cnt arena q) 5 := by
  intro cnt; induction cnt with
  | zero =>
    intro arena
    have hEq : ∀ q, (reTick3 <$> towerWarmupModel cfg hm1 lvl 0 arena q) = pure ((true, arena), q) := fun q => by
      unfold towerWarmupModel; rw [map_pure]; rfl
    simp_rw [hEq]; exact fuelShiftInv_pure (true, arena) 5
  | succ cnt ih =>
    intro arena
    have hEq : ∀ q, (reTick3 <$> towerWarmupModel cfg hm1 lvl (cnt + 1) arena q) =
        (do let r ← reTick3 <$> towerSupplyOneModel cfg hm1 lvl arena q
            if r.1.1 then reTick3 <$> towerWarmupModel cfg hm1 lvl cnt r.1.2 r.2
            else pure ((false, r.1.2), r.2)) := fun q => by
      conv_lhs => unfold towerWarmupModel
      rw [map_bind, bind_map_left]; congr 1; funext r
      rcases r with ⟨b, ar1, q1⟩; cases b with
      | true => dsimp only [reTick3]; simp only [↓reduceIte]
      | false => dsimp only [reTick3]; simp only [Bool.false_eq_true, ↓reduceIte, map_pure]; rfl
    simp_rw [hEq]
    refine fuelShiftInv_bind (c2 := fun r q1 => if r.1 then reTick3 <$> towerWarmupModel cfg hm1 lvl cnt r.2 q1 else pure ((false, r.2), q1))
      (towerSupplyOneModel_fuelShiftInv hV hm1 lvl arena) fun r => ?_
    rcases r with ⟨b, ar1⟩; cases b with
    | true => exact ih ar1
    | false => exact fuelShiftInv_pure (false, ar1) 5

theorem towerLvl1LoopModel_fuelShiftInv {cfg : TowerConfig} {sb : Nat} (hV : cfg.Valid sb)
    (hm1 : 1 ≤ cfg.m) (isShort : (Fin cfg.m → Int) → Bool) :
    ∀ n arena, FuelShiftInv (fun q => reTick4 <$> towerLvl1LoopModel cfg hm1 isShort n arena q) 5 := by
  intro n; induction n with
  | zero =>
    intro arena
    have hEq : ∀ q, (reTick4 <$> towerLvl1LoopModel cfg hm1 isShort 0 arena q) = pure ((0, none, arena), q) := fun q => by
      unfold towerLvl1LoopModel; rw [map_pure]; rfl
    simp_rw [hEq]; exact fuelShiftInv_pure (0, none, arena) 5
  | succ n ih =>
    intro arena
    have hEq : ∀ q, (reTick4 <$> towerLvl1LoopModel cfg hm1 isShort (n + 1) arena q) =
        (do let r ← reTick3 <$> towerSampleModel cfg hm1 2 arena q
            match r.1.1 with
            | none => pure ((2, none, r.1.2), r.2)
            | some w =>
              match r.1.2.oneSlot 1 (towerCoset cfg 1 w) with
              | none =>
                if towerStoreCheck cfg 1 w then
                  reTick4 <$> towerLvl1LoopModel cfg hm1 isShort n (r.1.2.setOneSlot 1 (towerCoset cfg 1 w) (some w)) r.2
                else pure ((2, none, r.1.2), r.2)
              | some wOld =>
                let ar2 := r.1.2.setOneSlot 1 (towerCoset cfg 1 w) none
                if isShort (fun j => (w j + wOld j) / 2) then
                  pure ((1, some (fun j => (w j + wOld j) / 2), ar2), r.2)
                else reTick4 <$> towerLvl1LoopModel cfg hm1 isShort n ar2 r.2) := fun q => by
      conv_lhs => unfold towerLvl1LoopModel
      rw [map_bind, bind_map_left]; congr 1; funext r
      rcases r with ⟨o, ar1, q1⟩; cases o with
      | none => rw [map_pure]; rfl
      | some w =>
        dsimp only [reTick3]
        cases ar1.oneSlot 1 (towerCoset cfg 1 w) with
        | none =>
          by_cases hst : towerStoreCheck cfg 1 w = true
          · simp only [hst, ↓reduceIte]
          · simp only [hst, Bool.false_eq_true, ↓reduceIte, map_pure]; rfl
        | some wOld =>
          by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true
          · simp only [hsh, ↓reduceIte, map_pure]; rfl
          · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
    simp_rw [hEq]
    refine fuelShiftInv_bind (c2 := fun r q1 => match r.1 with
      | none => pure ((2, none, r.2), q1)
      | some w => match r.2.oneSlot 1 (towerCoset cfg 1 w) with
        | none => if towerStoreCheck cfg 1 w then reTick4 <$> towerLvl1LoopModel cfg hm1 isShort n (r.2.setOneSlot 1 (towerCoset cfg 1 w) (some w)) q1
          else pure ((2, none, r.2), q1)
        | some wOld => let ar2 := r.2.setOneSlot 1 (towerCoset cfg 1 w) none
          if isShort (fun j => (w j + wOld j) / 2) then pure ((1, some (fun j => (w j + wOld j) / 2), ar2), q1)
          else reTick4 <$> towerLvl1LoopModel cfg hm1 isShort n ar2 q1)
      (towerSampleModel_fuelShiftInv hV hm1 2 arena) fun r => ?_
    rcases r with ⟨o, ar1⟩; cases o with
    | none => exact fuelShiftInv_pure (2, none, ar1) 5
    | some w =>
      dsimp only
      cases ar1.oneSlot 1 (towerCoset cfg 1 w) with
      | none => dsimp only; split_ifs; · exact ih _
                · exact fuelShiftInv_pure (2, none, ar1) 5
      | some wOld => dsimp only; split_ifs; · exact fuelShiftInv_pure _ 5
                     · exact ih _

theorem towerRunModel_fuelShiftInv {cfg : TowerConfig} {sb : Nat} (hV : cfg.Valid sb)
    (hm1 : 1 ≤ cfg.m) (isShort : (Fin cfg.m → Int) → Bool) (arena : TowerArenaState cfg.m) :
    FuelShiftInv (fun q => reTick4 <$> towerRunModel cfg hm1 isShort arena q) 5 := by
  have hEq : ∀ q, (reTick4 <$> towerRunModel cfg hm1 isShort arena q) =
      (do let w3 ← reTick3 <$> towerWarmupModel cfg hm1 3 cfg.warm3 arena q
          if !w3.1.1 then pure ((2, none, w3.1.2), w3.2)
          else do
            let w2 ← reTick3 <$> towerWarmupModel cfg hm1 2 cfg.warm2 w3.1.2 w3.2
            if !w2.1.1 then pure ((2, none, w2.1.2), w2.2)
            else reTick4 <$> towerLvl1LoopModel cfg hm1 isShort (cfg.n1Outer * cfg.n1Inner) w2.1.2 w2.2) := fun q => by
    unfold towerRunModel; rw [map_bind, bind_map_left]; congr 1; funext w3
    rcases w3 with ⟨b3, ar3, q3⟩; cases b3 with
    | false => simp only [reTick3, Bool.not_false, ↓reduceIte, map_pure]; rfl
    | true =>
      simp only [reTick3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind, bind_map_left]
      congr 1; funext w2; rcases w2 with ⟨b2, ar2, q2⟩; cases b2 with
      | false => simp only [Bool.not_false, ↓reduceIte, map_pure]; rfl
      | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp_rw [hEq]
  refine fuelShiftInv_bind (c2 := fun w3 q3 => if !w3.1 then pure ((2, none, w3.2), q3) else do
      let w2 ← reTick3 <$> towerWarmupModel cfg hm1 2 cfg.warm2 w3.2 q3
      if !w2.1.1 then pure ((2, none, w2.1.2), w2.2)
      else reTick4 <$> towerLvl1LoopModel cfg hm1 isShort (cfg.n1Outer * cfg.n1Inner) w2.1.2 w2.2)
    (towerWarmupModel_fuelShiftInv hV hm1 3 cfg.warm3 arena) fun w3 => ?_
  split_ifs
  · exact fuelShiftInv_pure (2, none, w3.2) 5
  · refine fuelShiftInv_bind (c2 := fun w2 q2 => if !w2.1 then pure ((2, none, w2.2), q2) else
        reTick4 <$> towerLvl1LoopModel cfg hm1 isShort (cfg.n1Outer * cfg.n1Inner) w2.2 q2)
      (towerWarmupModel_fuelShiftInv hV hm1 2 cfg.warm2 w3.2) fun w2 => ?_
    split_ifs
    · exact fuelShiftInv_pure (2, none, w2.2) 5
    · exact towerLvl1LoopModel_fuelShiftInv hV hm1 isShort (cfg.n1Outer * cfg.n1Inner) w2.2

/-- Exact Chebyshev tick budget for `N` `klein1DCondDomDist` draws (`≥ 21/20 * (N * 30)`). -/
def chebTickBudget (N : Nat) : Nat := (21 * 30 * N + 19) / 20

theorem chebTickBudget_ge_real (N : Nat) :
    (21 / 20 : ℝ) * ((N : ℝ) * 30) ≤ (chebTickBudget N : ℝ) := by
  unfold chebTickBudget
  have h1 : 21 * 30 * N ≤ 20 * ((21 * 30 * N + 19) / 20) := by omega
  have h1R : (21 : ℝ) * 30 * (N : ℝ) ≤ 20 * (((21 * 30 * N + 19) / 20 : Nat) : ℝ) := by exact_mod_cast h1
  linarith only [h1R]

/-- **Generic Sequential Trial Decoupling (`iterTrials_miss_prob_le`):** -/
noncomputable def iterTrials (step : Nat → ProbComp (Nat × Nat)) : Nat → Nat → ProbComp (Nat × Nat)
  | 0, q => pure (0, q)
  | n + 1, q => do
    let r ← step q
    if r.1 = 0 then iterTrials step n r.2 else pure r

theorem iterTrials_miss_prob_le {step : Nat → ProbComp (Nat × Nat)} {B_one : Nat} {pOv : ℝ≥0∞}
    (hfs : FuelShiftInv step 5)
    (hcode : ∀ q r, r ∈ support (step q) → r.1 = 0 ∨ r.1 = 1)
    (hov : ∀ q, Pr{let r ← step q}[B_one < q - r.2] ≤ pOv) :
    ∀ n q, n * B_one + 5 ≤ q →
      Pr{let r ← iterTrials step n q}[r.1 ≠ 1] ≤
        (Pr{let r ← step (B_one + 5)}[r.1 ≠ 1]) ^ n + (n : ℝ≥0∞) * pOv := by
  set pMiss : ℝ≥0∞ := Pr{let r ← step (B_one + 5)}[r.1 ≠ 1]
  have hpMiss_le1 : pMiss ≤ 1 := by
    let _ : MeasurableSpace (Nat × Nat) := ⊤; have : DiscreteMeasurableSpace (Nat × Nat) := ⟨fun _ => trivial⟩
    dsimp only [pMiss]; rw [prEvent_eq_evalDist_of_discrete]; exact MeasureTheory.prob_le_one
  intro n; induction n with
  | zero =>
    intro q _; unfold iterTrials
    rw [prEvent_pure, ite_eq_left_iff.mpr fun h => absurd Nat.zero_ne_one h]
    simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ n ih =>
    intro q hq; rw [Nat.add_mul, Nat.one_mul] at hq
    let _ : MeasurableSpace (Nat × Nat) := ⊤; have : DiscreteMeasurableSpace (Nat × Nat) := ⟨fun _ => trivial⟩
    unfold iterTrials; rw [prEvent_bind_eq_lintegral_of_discrete]
    have h1_eq : (∫⁻ r : Nat × Nat, (if B_one < q - r.2 then (1 : ℝ≥0∞) else 0) ∂𝒟[step q]) =
        Pr{let r ← step q}[B_one < q - r.2] := by
      rw [prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
      exact lintegral_congr fun r => by by_cases h : B_one < q - r.2 <;> simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, Pi.one_apply]
    have h2_le : (∫⁻ r : Nat × Nat, (if q - r.2 ≤ B_one then (if r.1 = 0 then pMiss ^ n + (n : ℝ≥0∞) * pOv else 0) else 0) ∂𝒟[step q]) ≤
        pMiss * (pMiss ^ n + (n : ℝ≥0∞) * pOv) := by
      have hsh := hfs.shift B_one q (B_one + 5) (by omega) le_rfl (fun a _ => if a = 0 then pMiss ^ n + (n : ℝ≥0∞) * pOv else 0)
      dsimp only [fuelLintegral] at hsh; rw [hsh]
      calc (∫⁻ r : Nat × Nat, (if (B_one + 5) - r.2 ≤ B_one then (if r.1 = 0 then pMiss ^ n + (n : ℝ≥0∞) * pOv else 0) else 0) ∂𝒟[step (B_one + 5)])
          ≤ ∫⁻ r : Nat × Nat, Set.indicator {r : Nat × Nat | r.1 ≠ 1} (fun _ => pMiss ^ n + (n : ℝ≥0∞) * pOv) r ∂𝒟[step (B_one + 5)] := by
            refine lintegral_mono fun r => ?_
            by_cases hr1 : r.1 = 0
            · have hmem : r ∈ ({r : Nat × Nat | r.1 ≠ 1} : Set (Nat × Nat)) := by simp only [Set.mem_ofPred_eq, hr1]; decide
              simp only [Set.indicator_of_mem hmem, hr1, ↓reduceIte]; split_ifs <;> [exact le_rfl; exact zero_le]
            · simp only [hr1, ↓reduceIte, ite_self, zero_le]
        _ = (pMiss ^ n + (n : ℝ≥0∞) * pOv) * pMiss := by
            rw [lintegral_indicator_const MeasurableSet.of_discrete]; dsimp only [pMiss]; rw [← prEvent_eq_evalDist_of_discrete]
        _ = pMiss * (pMiss ^ n + (n : ℝ≥0∞) * pOv) := mul_comm _ _
    have h3 : pMiss * (pMiss ^ n + (n : ℝ≥0∞) * pOv) ≤ pMiss ^ (n + 1) + (n : ℝ≥0∞) * pOv := by
      rw [mul_add, pow_succ']
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hpMiss_le1 zero_le).trans (one_mul _).le)
    refine le_trans ?_ (le_trans (add_le_add (hov q) h3) (by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; exact le_of_eq (by ring)))
    rw [← h1_eq]; refine le_trans ?_ (add_le_add le_rfl h2_le)
    rw [← lintegral_add_left Measurable.of_discrete]
    refine lintegral_mono_ae (evalDist.ae_of_forall_mem_support (step q) _ MeasurableSet.of_discrete fun r hr => ?_)
    by_cases hgt : B_one < q - r.2
    · simp only [hgt, show ¬(q - r.2 ≤ B_one) by omega, ↓reduceIte, add_zero]
      by_cases hr0 : r.1 = 0 <;> (simp only [hr0, ↓reduceIte, prEvent_eq_evalDist_of_discrete]; exact MeasureTheory.prob_le_one)
    · simp only [hgt, show q - r.2 ≤ B_one by omega, ↓reduceIte, zero_add]
      rcases hcode q r hr with h0 | h1
      · simp only [h0, ↓reduceIte]; exact ih r.2 (by have := hfs.q_le q r hr; omega)
      · simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, prEvent_pure, ne_eq, not_true_eq_false, le_refl]

-- =====================================================================
-- Section 5: Kernel-Verified 26-Dim `T_cap` & Budget-Splitting Certificates
-- =====================================================================

/-- Exact `RodataTables`-only 1-slot potential `KleinND` calls across levels `3..L_f`. -/
def maxTowerPotKlein (m : Nat) (isHeavy : Bool) : Nat :=
  ∑ j ∈ Finset.Icc 3 (towerLevels isHeavy),
    2 ^ (towerLevelDesc m isHeavy j).a * kleinUnit (towerLevels isHeavy) (j + 1)

/-- Exact `RodataTables`-only single-trial `KleinND` calls (`= towerRunMaxKleinCalls cfg`). -/
def maxTowerRunKleinCalls (m : Nat) (isHeavy : Bool) (n1Out n1In : Nat) : Nat :=
  let Lf := towerLevels isHeavy
  towerWarmupDraws m isHeavy 3 * kleinUnit Lf 4 +
  towerWarmupDraws m isHeavy 2 * kleinUnit Lf 3 +
  (n1Out * n1In) * kleinUnit Lf 2 +
  maxTowerPotKlein m isHeavy

theorem towerRunMaxKleinCalls_eq_max {cfg : TowerConfig} {m n1Out n1In : Nat} {isHeavy : Bool}
    (hLf : cfg.L_f = towerLevels isHeavy)
    (hw2 : cfg.warm2 = towerWarmupDraws m isHeavy 2)
    (hw3 : cfg.warm3 = towerWarmupDraws m isHeavy 3)
    (hOut : cfg.n1Outer = n1Out) (hIn : cfg.n1Inner = n1In)
    (hA : ∀ j ∈ Finset.Icc 3 (towerLevels isHeavy), (cfg.desc j).a = (towerLevelDesc m isHeavy j).a) :
    towerRunMaxKleinCalls cfg = maxTowerRunKleinCalls m isHeavy n1Out n1In := by
  unfold towerRunMaxKleinCalls maxTowerRunKleinCalls kleinMaxPotFrom maxTowerPotKlein
  rw [hLf, hw2, hw3, hOut, hIn, max_self]
  congr 1; exact Finset.sum_congr rfl fun j hj => by rw [hA j hj]

/-- Exact `(n1Out, n1In)` schedule matching `TrialLoopModel.phaseN1Schedule`. -/
def phaseN1Sched (m : Nat) (isHeavy isScaleA : Bool) (pIdx : Nat) : Nat × Nat :=
  if isHeavy then (1, (dimParams m).n1Heavy)
  else if isScaleA then (1024, scaleAN1Div1024 m pIdx)
  else (1024, lightN1Div1024 m pIdx)

/-- Worst-case `KleinND` calls across `cnt` consecutive primes (18 trials each) starting at `pStart`. -/
def maxPhaseKleinCalls (m : Nat) (isHeavy isScaleA : Bool) (pStart cnt : Nat) : Nat :=
  ∑ idx ∈ Finset.range cnt,
    18 * maxTowerRunKleinCalls m isHeavy
      (phaseN1Sched m isHeavy isScaleA (pStart + idx)).1
      (phaseN1Sched m isHeavy isScaleA (pStart + idx)).2

/-- Total worst-case `KleinND` calls across the ENTIRE 3-phase sweep for dimension `40 ≤ m ≤ 65`. -/
def sweepMaxKleinCalls (m : Nat) : Nat :=
  let dp := dimParams m
  (if dp.isTwoScale then maxPhaseKleinCalls m false true 7 (dp.nScaleAPrimes - 7) else 0) +
  maxPhaseKleinCalls m false false 0 dp.nLightPrimes +
  maxPhaseKleinCalls m true false dp.nLightPrimes (dp.jMax - dp.nLightPrimes)

/-- **Master 26-Dimension `T_cap` Tick-Budget Certificate (`40 ≤ m ≤ 65`):** -/
theorem sweepMaxKleinCalls_le_tCap :
    ∀ mIdx : Fin 26,
      let m := 40 + mIdx.val
      (21 * 30 * (m * sweepMaxKleinCalls m)) / 20 + 20 ≤ (dimParams m).tCap := by
  decide

/-- **Master 26-Dimension Single-Trial Chebyshev Denominator Certificate (`40 ≤ m ≤ 65`):** -/
theorem singleTrialKleinCalls_ge_1e14 :
    ∀ mIdx : Fin 26,
      let m := 40 + mIdx.val
      let dp := dimParams m
      (dp.isTwoScale = true →
        ∀ j ∈ List.range (dp.nScaleAPrimes - 7),
          10 ^ 14 ≤ m * maxTowerRunKleinCalls m false 1024 (scaleAN1Div1024 m (7 + j))) ∧
      (∀ i ∈ List.range dp.nLightPrimes,
        10 ^ 14 ≤ m * maxTowerRunKleinCalls m false 1024 (lightN1Div1024 m i)) ∧
      10 ^ 14 ≤ m * maxTowerRunKleinCalls m true 1 dp.n1Heavy := by
  decide

/-- **Automatic Prefix + 18-Trial Budget Splitting (`chebTickBudget_split_le_tCap`):** -/
theorem chebTickBudget_split_le_tCap {m N_pre N_one : Nat}
    (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (hsum : N_pre + 18 * N_one ≤ sweepMaxKleinCalls m) :
    chebTickBudget (m * N_pre) + 18 * chebTickBudget (m * N_one) + 5 ≤ (dimParams m).tCap := by
  have hcap := sweepMaxKleinCalls_le_tCap ⟨m - 40, by omega⟩
  simp only [show 40 + (m - 40) = m by omega] at hcap
  have hmul : 21 * 30 * (m * N_pre) + 18 * (21 * 30 * (m * N_one)) ≤ 21 * 30 * (m * sweepMaxKleinCalls m) := by
    have h1 : m * N_pre + 18 * (m * N_one) = m * (N_pre + 18 * N_one) := by ring
    have h2 : m * (N_pre + 18 * N_one) ≤ m * sweepMaxKleinCalls m := Nat.mul_le_mul_left m hsum
    have h3 : 21 * 30 * (m * N_pre) + 18 * (21 * 30 * (m * N_one)) = 21 * 30 * (m * (N_pre + 18 * N_one)) := by ring
    rw [h3]; exact Nat.mul_le_mul_left (21 * 30) h2
  unfold chebTickBudget
  have ha : (21 * 30 * (m * N_pre) + 19) / 20 ≤ (63 * (m * N_pre) + 1) / 2 := by omega
  have hb : (21 * 30 * (m * N_one) + 19) / 20 ≤ (63 * (m * N_one) + 1) / 2 := by omega
  have hc : (63 * (m * sweepMaxKleinCalls m)) / 2 = (21 * 30 * (m * sweepMaxKleinCalls m)) / 20 := by omega
  have hsum2 : m * N_pre + 18 * (m * N_one) ≤ m * sweepMaxKleinCalls m := by
    calc m * N_pre + 18 * (m * N_one) = m * (N_pre + 18 * N_one) := by ring
      _ ≤ m * sweepMaxKleinCalls m := Nat.mul_le_mul_left m hsum
  omega

/-- Concrete Chebyshev cap `≤ 3 / 10^{12}` whenever `10^{14} ≤ N`. -/
theorem cheb_cap_lt_3e_12 {N : Nat} (hN : 10 ^ 14 ≤ N) :
    400 * (550 : ℝ) / ((N : ℝ) * (30 : ℝ) ^ 2) ≤ 3 / 10 ^ 12 := by
  have hNR : (10 ^ 14 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [div_le_iff₀ (by positivity)]
  linarith only [hNR]

end Submission.Tower
