import Submission.Tower.TowerTrialCoupling

/-!
# Product-State Skeleton Calculus & FIFO Unconditioned Bounds (`TowerTrialSkel`)

Provides the exact product-state & FIFO distribution machinery consumed by `TowerTrialProb`:
1. **`idealSample_hi_eval`**: Universal upper 1-slot (`4 ≤ lvl ≤ L_f + 1`) continuation & Babai
   bad-store potential bound for `idealSample lvl` on `hiArenaPMF S`.
2. **`fifo_uncond_core` / `fifo3_uncond_bounds` / `fifo2_uncond_bounds`**: Unified two-stream
   FIFO unconditioned distribution bounds (`q_fifo3` sandwich `1/K_3^2 .. K_3^2`, `IsGoodLvlDist 2`,
   and Level-1 `a_t * q_1 ≤ p_W ≤ b_t * q_1` with `1/alpha ≤ a_t ≤ 1 ≤ b_t ≤ K_span * a_t`).
3. **Full Skeleton Operations**: `FullSkel.empty`, `fullArenaPMF_empty`, `fullArenaPMF_fifo3_len`,
   `fullArenaPMF_fifo2_len`, `fullArenaPMF_oneSlot1`, `fullArenaPMF_push3`, `fullArenaPMF_push2`,
   `fullArenaPMF_pop3`, `fullArenaPMF_pop2`, `fullArenaPMF_setOneSlot1`, `idealCosetPMF_isGood`,
   and `idealSample4_full_eval`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`, zero bare `linarith`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators ENNReal
open Submission.Klein Submission.Math.GaussianPoisson Submission.Math.TowerDistortion

namespace GoodTowerData

variable {cfg : TowerConfig} {sb : Nat} {isShort : (Fin cfg.m → Int) → Bool}
variable (G : GoodTowerData cfg sb isShort)

-- =====================================================================
-- Section 1: Upper 1-Slot Bad-Store Potential & `idealSample_hi_eval`
-- =====================================================================

/-- Number of empty 1-slot entries in `HiSkel` at level `lvl` (`0` outside `3..L_f`). -/
def hiEmptySlots (S : HiSkel cfg) (lvl : ℕ) : ℕ :=
  if hl : 3 ≤ lvl ∧ lvl ≤ cfg.L_f then
    (Finset.univ.filter fun c : Fin (2 ^ (cfg.desc lvl).a) => S.occ lvl hl.1 hl.2 c = false).card
  else 0

/-- Helper recursion (`k = L_f + 1 - l`) for upper 1-slot per-call Babai bad-store budget. -/
noncomputable def hiBadUnitAux : ℕ → ℝ≥0∞
  | 0 => 0
  | k + 1 =>
    let l := cfg.L_f - k
    2 * hiBadUnitAux k + 2 * ENNReal.ofReal (G.K l * G.babaiTail l)

/-- Per-call Babai bad-store budget at upper level `l` (`4 ≤ l ≤ L_f + 1`). -/
noncomputable def hiBadUnit (l : ℕ) : ℝ≥0∞ := G.hiBadUnitAux (cfg.L_f + 1 - l)

/-- Per-empty-slot Babai bad-store potential weight at upper level `l`. -/
noncomputable def hiSlotCost (l : ℕ) : ℝ≥0∞ :=
  G.hiBadUnit (l + 1) + ENNReal.ofReal (G.K l * G.babaiTail l)

/-- Total remaining upper-level Babai bad-store potential from `lvl` to `L_f`. -/
noncomputable def hiBadRem (S : HiSkel cfg) (lvl : ℕ) : ℝ≥0∞ :=
  ∑ l ∈ Finset.Icc lvl cfg.L_f, (hiEmptySlots S l : ℝ≥0∞) * G.hiSlotCost l

theorem hiBadUnit_top {l : ℕ} (htop : cfg.L_f < l) : G.hiBadUnit l = 0 := by
  unfold hiBadUnit; rw [show cfg.L_f + 1 - l = 0 by omega]; rfl

theorem hiBadUnit_eq_two_slotCost {l : ℕ} (hlL : l ≤ cfg.L_f) :
    G.hiBadUnit l = 2 * G.hiSlotCost l := by
  unfold hiBadUnit hiSlotCost
  have hk : cfg.L_f + 1 - l = (cfg.L_f + 1 - (l + 1)) + 1 := by omega
  have hl : cfg.L_f - (cfg.L_f + 1 - (l + 1)) = l := by omega
  rw [hk]; unfold hiBadUnitAux; dsimp only; rw [hl, mul_add]
  rfl

theorem hiBadRem_top (S : HiSkel cfg) {l : ℕ} (htop : cfg.L_f < l) : G.hiBadRem S l = 0 := by
  unfold hiBadRem; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem hiBadRem_split (S : HiSkel cfg) {l : ℕ} (hlL : l ≤ cfg.L_f) :
    G.hiBadRem S l = (hiEmptySlots S l : ℝ≥0∞) * G.hiSlotCost l + G.hiBadRem S (l + 1) := by
  unfold hiBadRem
  have h1 : Finset.Icc l cfg.L_f = insert l (Finset.Icc (l + 1) cfg.L_f) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

private theorem ennreal_tsum_sum {α β : Type*} [DecidableEq α] (s : Finset α) (f : α → β → ℝ≥0∞) :
    (∑' b, ∑ a ∈ s, f a b) = ∑ a ∈ s, ∑' b, f a b := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tsum_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [tsum_add, ih]

private theorem tsum_subtype_eq_of_zero_outside {α : Type} {M : Type*}
    [AddCommMonoid M] [TopologicalSpace M] (P : α → Prop) (f : α → M)
    (hsupp : ∀ x, f x ≠ 0 → P x) :
    (∑' x : {x : α // P x}, f x.val) = ∑' x, f x := by
  change (∑' x : ({x : α | P x} : Set α), f x.val) = ∑' x, f x
  exact tsum_subtype_eq_of_support_subset (s := {x : α | P x}) (f := f) fun x hx => hsupp x hx

private theorem tsum_pmfR_subtype {α : Type} (P : α → Prop) (p : PMF α)
    (hsupp : ∀ w, p w ≠ 0 → P w) :
    (∑' w : {w : α // P w}, pmfR p w.val) = 1 := by
  rw [tsum_subtype_eq_of_zero_outside P (pmfR p)
    (fun w hw => hsupp w fun h0 => hw (by unfold pmfR; rw [h0, ENNReal.toReal_zero]))]
  exact pmfR_tsum_eq_one p

/-- Any `IsGoodLvlDist l Kval p` (`1 ≤ l ≤ L_f`) has Babai store-check failure prob `≤ Kval * babaiTail l`. -/
theorem badStore_prob_le {l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) {Kval : ℝ}
    {p : PMF (Fin cfg.m → ℤ)} (hp : G.IsGoodLvlDist l Kval p) :
    (∑' w : Fin cfg.m → ℤ, p w * (if towerStoreCheck cfg l w then (0 : ℝ≥0∞) else 1)) ≤
      ENNReal.ofReal (Kval * G.babaiTail l) := by
  have hq_sum : Summable (fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} =>
      gaussianRho (G.s l) (G.emb w.val) / G.Z l) := (G.hZ_sum l hlL).summable.div_const _
  have hq_one : (∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w},
      gaussianRho (G.s l) (G.emb w.val) / G.Z l) = 1 := by
    rw [tsum_div_const, (G.hZ_sum l hlL).tsum_eq, div_self (G.hZ_pos l hlL).ne']
  have hp_sum : Summable (fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} => pmfR p w.val) :=
    (pmfR_summable p).subtype _
  have hp_one : (∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w}, pmfR p w.val) = 1 :=
    tsum_pmfR_subtype (cfg.lvlMem (l + 1)) p hp.1
  have hpt := hp.2.pointwise_bounds (fun _ => div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos l hlL).le)
    hp_sum hq_sum hp_one hq_one
  have hK_nn : 0 ≤ Kval := by
    obtain ⟨a, b, ha, hab, hKb, _⟩ := hp.2; nlinarith only [ha, hab, hKb]
  have hts_sub : (∑' w : Fin cfg.m → ℤ, p w * (if towerStoreCheck cfg l w then (0 : ℝ≥0∞) else 1)) =
      ∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w},
        p w.val * (if towerStoreCheck cfg l w.val then (0 : ℝ≥0∞) else 1) :=
    (tsum_subtype_eq_of_zero_outside (cfg.lvlMem (l + 1))
      (fun w => p w * (if towerStoreCheck cfg l w then (0 : ℝ≥0∞) else 1))
      fun w hw => hp.1 w fun h0 => hw (by rw [h0, zero_mul])).symm
  rw [hts_sub]
  have hsum_bad : Summable fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} =>
      if towerStoreCheck cfg l w.val = false then gaussianRho (G.s l) (G.emb w.val) / G.Z l else 0 :=
    hq_sum.of_nonneg_of_le (fun w => by split_ifs <;> [exact div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos l hlL).le; exact le_rfl])
      (fun w => by split_ifs <;> [exact le_rfl; exact div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos l hlL).le])
  calc (∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w},
          p w.val * (if towerStoreCheck cfg l w.val then (0 : ℝ≥0∞) else 1))
      ≤ ∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w},
          ENNReal.ofReal (Kval * (if towerStoreCheck cfg l w.val = false then gaussianRho (G.s l) (G.emb w.val) / G.Z l else 0)) := by
        refine tsum_le_tsum fun w => ?_
        cases hst : towerStoreCheck cfg l w.val with
        | true => simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, ENNReal.ofReal_zero, le_refl]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
          rw [← pmfR_ofReal p w.val]
          exact ENNReal.ofReal_le_ofReal (hpt w).2
    _ = ENNReal.ofReal (∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w},
          Kval * (if towerStoreCheck cfg l w.val = false then gaussianRho (G.s l) (G.emb w.val) / G.Z l else 0)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun w => mul_nonneg hK_nn (by split_ifs <;> [exact div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos l hlL).le; exact le_rfl]))
          (hsum_bad.mul_left Kval)]
    _ ≤ ENNReal.ofReal (Kval * G.babaiTail l) := by
        rw [tsum_mul_left]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (G.hbabai_tail l hl1 hlL) hK_nn)

private theorem towerArena_ext {m : ℕ} {a b : TowerArenaState m}
    (h1 : ∀ l c, a.oneSlot l c = b.oneSlot l c)
    (h2 : ∀ l c, a.fifo l c = b.fifo l c) : a = b := by
  cases a; cases b; congr 1 <;> funext l c
  · exact h1 l c
  · exact h2 l c

private theorem hiArenaPMF_update_oneSlot
    (hLf4 : 4 ≤ cfg.L_f)
    (f2 : Nat → List (Fin cfg.m → ℤ)) (os1 : Nat → Option (Fin cfg.m → ℤ))
    {lvl : ℕ} (hl3 : 3 ≤ lvl) (hlL : lvl ≤ cfg.L_f) (c : Fin (2 ^ (cfg.desc lvl).a))
    (S_a : HiSkel cfg) (oc' : Bool) (d' : PMF (Fin cfg.m → ℤ)) :
    let S_b : HiSkel cfg :=
      ⟨fun l' h3' hL' c' => if h : l' = lvl then
          (if c' = h ▸ c then oc' else S_a.occ l' h3' hL' c') else S_a.occ l' h3' hL' c',
       fun l' h3' hL' c' => if h : l' = lvl then
          (if c' = h ▸ c then d' else S_a.ds l' h3' hL' c') else S_a.ds l' h3' hL' c'⟩
    (hiArenaPMF S_a f2 os1).bind (fun ar1 =>
      (if oc' then d'.map some else PMF.pure none).map fun v => ar1.setOneSlot lvl c.val v) =
    hiArenaPMF S_b f2 os1 := by
  intro S_b
  let mOpt : PMF (Option (Fin cfg.m → ℤ)) := if oc' then d'.map some else PMF.pure none
  have hgen : ∀ (k : ℕ) (ar0 : TowerArenaState cfg.m),
      (cfg.L_f - k < lvl → (buildHiArena S_a f2 os1 k ar0).bind (fun ar1 =>
        mOpt.map fun v => ar1.setOneSlot lvl c.val v) =
        buildHiArena S_b f2 os1 k ar0) ∧
      (lvl ≤ cfg.L_f - k → (buildHiArena S_a f2 os1 k ar0).bind (fun ar1 =>
        mOpt.map fun v => ar1.setOneSlot lvl c.val v) =
        mOpt.bind fun v => buildHiArena S_b f2 os1 k (ar0.setOneSlot lvl c.val v)) := by
    intro k; induction k with
    | zero =>
      intro ar0; constructor
      · intro hlt; omega
      · intro _; unfold buildHiArena; rw [PMF.pure_bind, pmf_map_eq_bind]
    | succ k ihk =>
      intro ar0
      have hSb_ne : ∀ l' h3' hL', l' ≠ lvl → S_b.lvlPMF l' h3' hL' = S_a.lvlPMF l' h3' hL' :=
        fun l' h3' hL' hne => by
          unfold HiSkel.lvlPMF; congr 1; funext c'
          dsimp only [S_b]; simp only [hne, ↓reduceDIte]
      constructor
      · intro hlt
        unfold buildHiArena; dsimp only
        by_cases hll : cfg.L_f - k = lvl
        · have h3L : 3 ≤ cfg.L_f - k ∧ cfg.L_f - k ≤ cfg.L_f := ⟨by omega, by omega⟩
          simp only [h3L, and_self, ↓reduceDIte]
          have hupd_lvl : (S_a.lvlPMF (cfg.L_f - k) h3L.1 h3L.2).bind (fun tbl =>
              mOpt.map fun v => Function.update tbl (hll ▸ c) v) =
              S_b.lvlPMF (cfg.L_f - k) h3L.1 h3L.2 := by
            unfold HiSkel.lvlPMF; rw [piPMF_update_eq]; congr 1; funext c'
            by_cases hcc : c' = hll ▸ c
            · subst hcc; simp only [Function.update_self, S_b, hll, ↓reduceDIte, ↓reduceIte, mOpt]
            · simp only [Function.update_of_ne hcc, S_b, hll, ↓reduceDIte, hcc, ↓reduceIte]
          rw [PMF.bind_bind]
          have hstep2 : ∀ tbl : Fin (2 ^ (cfg.desc (cfg.L_f - k)).a) → Option (Fin cfg.m → ℤ),
              (buildHiArena S_a f2 os1 k ⟨fun l' c' =>
                  if l' = cfg.L_f - k then if hc : c' < 2 ^ (cfg.desc (cfg.L_f - k)).a then tbl ⟨c', hc⟩ else none
                  else ar0.oneSlot l' c', ar0.fifo⟩).bind (fun ar1 =>
                mOpt.map fun v => ar1.setOneSlot lvl c.val v) =
              mOpt.bind fun v =>
                buildHiArena S_b f2 os1 k ⟨fun l' c' =>
                  if l' = cfg.L_f - k then if hc : c' < 2 ^ (cfg.desc (cfg.L_f - k)).a then
                    Function.update tbl (hll ▸ c) v ⟨c', hc⟩ else none
                  else ar0.oneSlot l' c', ar0.fifo⟩ := fun tbl => by
            rw [(ihk _).2 (by omega)]
            refine congrArg (PMF.bind mOpt) (funext fun v => ?_)
            have hst_eq : ({ oneSlot := fun l' c' =>
                if l' = cfg.L_f - k then if hc : c' < 2 ^ (cfg.desc (cfg.L_f - k)).a then tbl ⟨c', hc⟩ else none
                else ar0.oneSlot l' c', fifo := ar0.fifo } : TowerArenaState cfg.m).setOneSlot lvl c.val v =
              { oneSlot := fun l' c' =>
                if l' = cfg.L_f - k then if hc : c' < 2 ^ (cfg.desc (cfg.L_f - k)).a then
                  Function.update tbl (hll ▸ c) v ⟨c', hc⟩ else none
                else ar0.oneSlot l' c', fifo := ar0.fifo } := by
              cases hll
              refine towerArena_ext (fun l' c' => ?_) (fun _ _ => rfl)
              unfold TowerArenaState.setOneSlot; dsimp only
              by_cases h1 : l' = cfg.L_f - k
              · subst h1; by_cases h2 : c' = c.val
                · subst h2; simp only [and_self, ↓reduceIte, c.isLt, ↓reduceDIte, Function.update_self]
                · simp only [h2, and_false, ↓reduceIte]
                  split_ifs with hc
                  · rw [Function.update_of_ne (fun h => h2 (congrArg Fin.val h))]
                  · rfl
              · simp only [h1, false_and, ↓reduceIte]
            rw [hst_eq]
          simp_rw [hstep2]
          rw [← hupd_lvl, PMF.bind_bind]
          refine congrArg (PMF.bind _) (funext fun tbl => ?_)
          rw [pmf_map_eq_bind, PMF.bind_bind]
          exact congrArg (PMF.bind mOpt) (funext fun v => by rw [PMF.pure_bind])
        · by_cases h3L : 3 ≤ cfg.L_f - k ∧ cfg.L_f - k ≤ cfg.L_f
          · simp only [h3L, and_self, ↓reduceDIte, hSb_ne _ h3L.1 h3L.2 hll]; rw [PMF.bind_bind]
            exact congrArg (PMF.bind _) (funext fun tbl => (ihk _).1 (by omega))
          · simp only [h3L, ↓reduceDIte]; exact (ihk ar0).1 (by omega)
      · intro hge
        have hne : cfg.L_f - k ≠ lvl := by omega
        unfold buildHiArena; dsimp only
        by_cases h3L : 3 ≤ cfg.L_f - k ∧ cfg.L_f - k ≤ cfg.L_f
        · simp only [h3L, and_self, ↓reduceDIte, hSb_ne _ h3L.1 h3L.2 hne]; rw [PMF.bind_bind]
          have hstep : ∀ tbl : Fin (2 ^ (cfg.desc (cfg.L_f - k)).a) → Option (Fin cfg.m → ℤ),
              (buildHiArena S_a f2 os1 k ⟨fun l' c' =>
                if l' = cfg.L_f - k then if hc : c' < 2 ^ (cfg.desc (cfg.L_f - k)).a then tbl ⟨c', hc⟩ else none
                else ar0.oneSlot l' c', ar0.fifo⟩).bind (fun ar1 =>
              mOpt.map fun v => ar1.setOneSlot lvl c.val v) =
            mOpt.bind fun v =>
              buildHiArena S_b f2 os1 k ⟨fun l' c' =>
                if l' = cfg.L_f - k then if hc : c' < 2 ^ (cfg.desc (cfg.L_f - k)).a then tbl ⟨c', hc⟩ else none
                else (ar0.setOneSlot lvl c.val v).oneSlot l' c', ar0.fifo⟩ := fun tbl => by
            rw [(ihk _).2 (by omega)]
            refine congrArg (PMF.bind mOpt) (funext fun v => congrArg (buildHiArena S_b f2 os1 k) ?_)
            refine towerArena_ext (fun l' c' => ?_) (fun _ _ => rfl)
            unfold TowerArenaState.setOneSlot; dsimp only
            by_cases h1 : l' = cfg.L_f - k
            · subst h1; simp only [hne, false_and, ↓reduceIte]
            · simp only [h1, ↓reduceIte]
          simp_rw [hstep]; rw [PMF.bind_comm]
          rfl
        · rw [dite_eq_right h3L]; conv_rhs => arg 2; ext v; rw [dite_eq_right h3L]
          exact (ihk ar0).2 (by omega)
  unfold hiArenaPMF; exact (hgen (cfg.L_f + 1 - 3) _).1 (by omega)

private def hiSkelSet (S : HiSkel cfg) (lvl : ℕ) (c : Fin (2 ^ (cfg.desc lvl).a))
    (oc' : Bool) (d' : PMF (Fin cfg.m → ℤ)) : HiSkel cfg :=
  ⟨fun l' h3' hL' c' => if h : l' = lvl then
      (if c' = h ▸ c then oc' else S.occ l' h3' hL' c') else S.occ l' h3' hL' c',
   fun l' h3' hL' c' => if h : l' = lvl then
      (if c' = h ▸ c then d' else S.ds l' h3' hL' c') else S.ds l' h3' hL' c'⟩

private theorem hiSkelSet_self (S : HiSkel cfg) {lvl : ℕ} (hl3 : 3 ≤ lvl) (hlL : lvl ≤ cfg.L_f)
    (c : Fin (2 ^ (cfg.desc lvl).a)) :
    hiSkelSet S lvl c (S.occ lvl hl3 hlL c) (S.ds lvl hl3 hlL c) = S := by
  cases S; unfold hiSkelSet; dsimp only; congr 1
  · funext l' h3' hL' c'
    by_cases h1 : l' = lvl
    · subst h1; rw [dite_eq_left rfl]; by_cases h2 : c' = c
      · subst h2; rw [ite_eq_left rfl]
      · rw [ite_eq_right h2]
    · rw [dite_eq_right h1]
  · funext l' h3' hL' c'
    by_cases h1 : l' = lvl
    · subst h1; rw [dite_eq_left rfl]; by_cases h2 : c' = c
      · subst h2; rw [ite_eq_left rfl]
      · rw [ite_eq_right h2]
    · rw [dite_eq_right h1]

private theorem hiArenaPMF_set_some
    (hLf4 : 4 ≤ cfg.L_f)
    (f2 : Nat → List (Fin cfg.m → ℤ)) (os1 : Nat → Option (Fin cfg.m → ℤ))
    {lvl : ℕ} (hl3 : 3 ≤ lvl) (hlL : lvl ≤ cfg.L_f) (c : Fin (2 ^ (cfg.desc lvl).a))
    (S_a : HiSkel cfg) (d' : PMF (Fin cfg.m → ℤ)) :
    (hiArenaPMF S_a f2 os1).bind (fun ar1 => d'.map fun w => ar1.setOneSlot lvl c.val (some w)) =
    hiArenaPMF (hiSkelSet S_a lvl c true d') f2 os1 := by
  have h := hiArenaPMF_update_oneSlot hLf4 f2 os1 hl3 hlL c S_a true d'
  dsimp only at h
  rw [ite_eq_left rfl, pmf_map_eq_bind] at h
  refine (congrArg (PMF.bind (hiArenaPMF S_a f2 os1)) (funext fun ar1 => ?_)).trans h
  rw [pmf_map_eq_bind, pmf_map_eq_bind, PMF.bind_bind]
  exact congrArg (PMF.bind d') (funext fun w => by rw [PMF.pure_bind])

private theorem hiArenaPMF_oneSlot_none_of_false
    (hLf4 : 4 ≤ cfg.L_f)
    (f2 : Nat → List (Fin cfg.m → ℤ)) (os1 : Nat → Option (Fin cfg.m → ℤ))
    {lvl : ℕ} (hl3 : 3 ≤ lvl) (hlL : lvl ≤ cfg.L_f) (c : Fin (2 ^ (cfg.desc lvl).a))
    (S_a : HiSkel cfg) (hocc : S_a.occ lvl hl3 hlL c = false)
    (ar1 : TowerArenaState cfg.m) (har1 : hiArenaPMF S_a f2 os1 ar1 ≠ 0) :
    ar1.oneSlot lvl c.val = none := by
  have hself := hiArenaPMF_update_oneSlot hLf4 f2 os1 hl3 hlL c S_a false (S_a.ds lvl hl3 hlL c)
  change (hiArenaPMF S_a f2 os1).bind _ =
    hiArenaPMF (hiSkelSet S_a lvl c false (S_a.ds lvl hl3 hlL c)) f2 os1 at hself
  rw [← hocc, hiSkelSet_self S_a hl3 hlL c] at hself
  rw [← hself, hocc, ite_eq_right Bool.false_ne_true] at har1
  simp_rw [PMF.pure_map] at har1
  rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at har1
  rcases har1 with ⟨ar0, _, hpu⟩; rw [PMF.mem_support_pure_iff] at hpu; subst hpu
  unfold TowerArenaState.setOneSlot; dsimp only; rw [ite_eq_left ⟨rfl, rfl⟩]

private theorem tsum_condCoset_eq (cfg : TowerConfig) (lvl c : ℕ)
    (p_w : PMF (Fin cfg.m → ℤ))
    (hZp_pos : 0 < ∑' w, if towerCoset cfg lvl w = c then pmfR p_w w else 0)
    (g : (Fin cfg.m → ℤ) → ℝ≥0∞) :
    (∑' w, (if towerCoset cfg lvl w = c then p_w w else 0) * g w) =
    ENNReal.ofReal (∑' w, if towerCoset cfg lvl w = c then pmfR p_w w else 0) *
      ∑' w, condCosetPMF cfg lvl c p_w hZp_pos w * g w := by
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [← mul_assoc]
  refine congrArg (· * g w) ?_
  unfold condCosetPMF
  change (if towerCoset cfg lvl w = c then p_w w else 0) =
    ENNReal.ofReal (∑' (w : Fin cfg.m → ℤ), if towerCoset cfg lvl w = c then pmfR p_w w else 0) *
      ENNReal.ofReal ((if towerCoset cfg lvl w = c then pmfR p_w w else 0) /
        ∑' (w : Fin cfg.m → ℤ), if towerCoset cfg lvl w = c then pmfR p_w w else 0)
  by_cases hwc : towerCoset cfg lvl w = c
  · rw [ite_eq_left hwc, ite_eq_left hwc, ← ENNReal.ofReal_mul hZp_pos.le,
        mul_div_cancel₀ _ hZp_pos.ne', pmfR_ofReal]
  · rw [ite_eq_right hwc, ite_eq_right hwc, zero_div, ENNReal.ofReal_zero, mul_zero]

/-- **Universal Upper 1-Slot Continuation & Babai Potential Lemma (`3 ≤ lvl ≤ L_f + 1`):**
Any `idealSample lvl` starting from a valid upper 1-slot product arena `hiArenaPMF S` outputs a
mixture of valid updated `S'` paired with an independent `p_out` satisfying `IsGoodLvlDist (lvl - 1) (K (lvl - 1))`,
while tracking `cBad * r.badStore` with exact potential `hiBadUnit lvl + hiBadRem S lvl`! -/
theorem idealSample_hi_eval
    (f2 : Nat → List (Fin cfg.m → ℤ)) (os1 : Nat → Option (Fin cfg.m → ℤ))
    (cBad : ℝ≥0∞) :
    ∀ (lvl : ℕ) (hl3 : 3 ≤ lvl) (hlTop : lvl ≤ cfg.L_f + 1)
      (S : HiSkel cfg) (hS : G.hiSkelValid S)
      (Φ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞) (B : ℝ≥0∞),
      (∀ (S' : HiSkel cfg), G.hiSkelValid S' →
        (∀ l (h3 : 3 ≤ l) (hL : l ≤ cfg.L_f), l < lvl → S'.occ l h3 hL = S.occ l h3 hL ∧ S'.ds l h3 hL = S.ds l h3 hL) →
        ∀ (p_out : PMF (Fin cfg.m → ℤ)), G.IsGoodLvlDist (lvl - 1) (G.K (lvl - 1)) p_out →
          (∑' w, p_out w * ∑' ar', hiArenaPMF S' f2 os1 ar' * Φ w ar') ≤ B + cBad * G.hiBadRem S' lvl) →
      (∑' ar, hiArenaPMF S f2 os1 ar * ∑' r, G.idealSample lvl ar r * (cBad * (r.badStore : ℝ≥0∞) + Φ r.w r.ar)) ≤
        B + cBad * (G.hiBadUnit lvl + G.hiBadRem S lvl) := by
  intro lvl hl3 hlTop S
  induction hpair : (cfg.L_f + 1 - lvl, hiEmptySlots S lvl)
    using WellFounded.induction (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
    generalizing lvl S with
  | h pair ih =>
    intro hS Φ B hB
    by_cases htop : cfg.L_f < lvl
    · have hl_eq : lvl = cfg.L_f + 1 := by omega
      subst hl_eq
      have htop_good : G.IsGoodLvlDist cfg.L_f (G.K cfg.L_f) G.pTop := ⟨G.hTop_supp, G.hTop_K⟩
      have heq : (∑' ar, hiArenaPMF S f2 os1 ar * ∑' r, G.idealSample (cfg.L_f + 1) ar r *
            (cBad * (r.badStore : ℝ≥0∞) + Φ r.w r.ar)) =
          ∑' w, G.pTop w * ∑' ar, hiArenaPMF S f2 os1 ar * Φ w ar := by
        have hstep : ∀ ar, (∑' r, G.idealSample (cfg.L_f + 1) ar r * (cBad * (r.badStore : ℝ≥0∞) + Φ r.w r.ar)) =
            ∑' w, G.pTop w * Φ w ar := fun ar => by
          unfold idealSample; simp only [Nat.lt_succ_self, ↓reduceDIte]
          rw [pmf_map_eq_bind]
          simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          refine tsum_congr fun w => ?_
          rw [tsum_eq_single ⟨w, ar, 0, 0, 1⟩ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, mul_zero, zero_mul]),
              PMF.pure_apply_self, mul_one, Nat.cast_zero, mul_zero, zero_add]
        simp_rw [hstep, ← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        exact tsum_congr fun w => tsum_congr fun ar => by ring
      rw [heq, G.hiBadUnit_top (Nat.lt_succ_self _), zero_add]
      exact hB S hS (fun _ _ _ _ => ⟨rfl, rfl⟩) G.pTop htop_good
    · have hlL : lvl ≤ cfg.L_f := by omega
      let cont : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun w ar1 =>
        let c := towerCoset cfg lvl w
        match ar1.oneSlot lvl c with
        | some wOld => Φ (fun j => (w j + wOld j) / 2) (ar1.setOneSlot lvl c none)
        | none =>
          cBad * (if towerStoreCheck cfg lvl w then (0 : ℝ≥0∞) else 1) +
          ∑' r2, G.idealSample lvl (ar1.setOneSlot lvl c (some w)) r2 * (cBad * (r2.badStore : ℝ≥0∞) + Φ r2.w r2.ar)
      have hstep_eq : ∀ ar,
          (∑' r, G.idealSample lvl ar r * (cBad * (r.badStore : ℝ≥0∞) + Φ r.w r.ar)) =
          ∑' r1, G.idealSample (lvl + 1) ar r1 * (cBad * (r1.badStore : ℝ≥0∞) + cont r1.w r1.ar) := fun ar => by
        have hdef : G.idealSample lvl ar =
            (G.idealSample (lvl + 1) ar).bind fun r1 =>
              let c := towerCoset cfg lvl r1.w
              match r1.ar.oneSlot lvl c with
              | some wOld =>
                PMF.pure ⟨fun j => (r1.w j + wOld j) / 2, r1.ar.setOneSlot lvl c none,
                  r1.uf2, r1.badStore, r1.nCalls⟩
              | none =>
                let ar2 := r1.ar.setOneSlot lvl c (some r1.w)
                if ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < ar2.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) then
                  (G.idealSample lvl ar2).map fun r2 =>
                    ⟨r2.w, r2.ar, r1.uf2 + r2.uf2,
                     r1.badStore + (if towerStoreCheck cfg lvl r1.w then 0 else 1) + r2.badStore,
                     r1.nCalls + r2.nCalls⟩
                else
                  PMF.pure ⟨0, ar2, r1.uf2,
                    r1.badStore + (if towerStoreCheck cfg lvl r1.w then 0 else 1) + 1, r1.nCalls⟩ := by
          conv_lhs => unfold idealSample
          rw [dite_eq_right htop, dite_eq_left hl3]
          refine congrArg (PMF.bind (G.idealSample (lvl + 1) ar)) (funext fun r1 => ?_)
          dsimp only
          cases r1.ar.oneSlot lvl (towerCoset cfg lvl r1.w) with
          | some wOld => rfl
          | none =>
            by_cases hdec' : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) <
                (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a)
            · simp only [hdec', ↓reduceDIte, ↓reduceIte]
            · simp only [hdec', ↓reduceDIte, ↓reduceIte]
        rw [hdef]
        trans (∑' r : IdealRes cfg.m, ∑' r1 : IdealRes cfg.m, G.idealSample (lvl + 1) ar r1 *
              ((match r1.ar.oneSlot lvl (towerCoset cfg lvl r1.w) with
                | some wOld => PMF.pure (⟨fun j => (r1.w j + wOld j) / 2, r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) none, r1.uf2, r1.badStore, r1.nCalls⟩ : IdealRes cfg.m)
                | none =>
                  let ar2 := r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)
                  if ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < ar2.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) then
                    (G.idealSample lvl ar2).map fun r2 : IdealRes cfg.m =>
                      (⟨r2.w, r2.ar, r1.uf2 + r2.uf2,
                       r1.badStore + (if towerStoreCheck cfg lvl r1.w then 0 else 1) + r2.badStore,
                       r1.nCalls + r2.nCalls⟩ : IdealRes cfg.m)
                  else
                    PMF.pure (⟨0, ar2, r1.uf2,
                      r1.badStore + (if towerStoreCheck cfg lvl r1.w then 0 else 1) + 1, r1.nCalls⟩ : IdealRes cfg.m)) r *
               (cBad * (r.badStore : ℝ≥0∞) + Φ r.w r.ar)))
        · refine tsum_congr fun r => ?_
          rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun r1 => mul_assoc _ _ _
        rw [tsum_comm]
        refine tsum_congr fun r1 => ?_
        by_cases hr1 : G.idealSample (lvl + 1) ar r1 = 0
        · rw [hr1]; simp only [zero_mul, tsum_zero]
        · rw [ENNReal.tsum_mul_left]
          refine congrArg (G.idealSample (lvl + 1) ar r1 * ·) ?_
          dsimp only [cont]
          cases hos : r1.ar.oneSlot lvl (towerCoset cfg lvl r1.w) with
          | some wOld =>
            rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]),
                PMF.pure_apply_self, one_mul]
          | none =>
            have hc_lt := towerCoset_lt G.hValid (by omega) hlL r1.w
            have hocc_eq : r1.ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) = ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) := by
              have hs := G.idealSample_oneSlot_below (lvl + 1) ar r1 hr1 lvl (Nat.lt_succ_self lvl)
              unfold TowerArenaState.oneSlotOcc; simp_rw [hs]
            have hdec : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) <
                (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) := by
              rw [oneSlotOcc_insert r1.ar hc_lt hos, hocc_eq]; omega
            rw [ite_eq_left hdec, pmf_map_eq_bind]
            simp_rw [PMF.bind_apply]
            simp_rw [← ENNReal.tsum_mul_right]
            rw [tsum_comm]
            have hsum_r2 : ∀ r2, (∑' r, G.idealSample lvl (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)) r2 *
                ((PMF.pure (⟨r2.w, r2.ar, r1.uf2 + r2.uf2,
                  r1.badStore + (if towerStoreCheck cfg lvl r1.w then 0 else 1) + r2.badStore,
                  r1.nCalls + r2.nCalls⟩ : IdealRes cfg.m)) r * (cBad * (r.badStore : ℝ≥0∞) + Φ r.w r.ar))) =
                G.idealSample lvl (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)) r2 *
                  (cBad * (r1.badStore : ℝ≥0∞) + cBad * (if towerStoreCheck cfg lvl r1.w then (0 : ℝ≥0∞) else 1)) +
                G.idealSample lvl (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)) r2 *
                  (cBad * (r2.badStore : ℝ≥0∞) + Φ r2.w r2.ar) := fun r2 => by
              rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul, mul_zero]),
                  PMF.pure_apply_self, one_mul]
              dsimp only; rw [Nat.cast_add, Nat.cast_add, mul_add, mul_add, ← mul_add]
              congr 1
              have hcast : ((if towerStoreCheck cfg lvl r1.w then 0 else 1 : ℕ) : ℝ≥0∞) =
                  if towerStoreCheck cfg lvl r1.w then (0 : ℝ≥0∞) else 1 := by
                split_ifs <;> simp only [Nat.cast_zero, Nat.cast_one]
              rw [hcast]; ring
            rw [tsum_congr fun r2 => (tsum_congr fun r => mul_assoc _ _ _).trans (hsum_r2 r2),
                tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, add_assoc]
      simp_rw [hstep_eq]
      let B1 : ℝ≥0∞ := B + cBad * (((hiEmptySlots S lvl + 1 : ℕ) : ℝ≥0∞) * G.hiSlotCost lvl +
        ENNReal.ofReal (G.K lvl * G.babaiTail lvl))
      have hB1_eq : B1 + cBad * (G.hiBadUnit (lvl + 1) + G.hiBadRem S (lvl + 1)) =
          B + cBad * (G.hiBadUnit lvl + G.hiBadRem S lvl) := by
        dsimp only [B1]
        rw [G.hiBadRem_split S hlL, G.hiBadUnit_eq_two_slotCost hlL, Nat.cast_add, Nat.cast_one]
        have hsc : G.hiSlotCost lvl = G.hiBadUnit (lvl + 1) + ENNReal.ofReal (G.K lvl * G.babaiTail lvl) := rfl
        rw [hsc]; ring
      rw [← hB1_eq]
      refine ih (cfg.L_f + 1 - (lvl + 1), hiEmptySlots S (lvl + 1))
        (by rw [← hpair]; exact Prod.Lex.left _ _ (show cfg.L_f + 1 - (lvl + 1) < cfg.L_f + 1 - lvl by omega))
        (lvl + 1) (by omega) (by omega) S rfl hS cont B1 ?_
      intro S1 hS1 hS1_eq p_w hp_w
      have hS1_emp : hiEmptySlots S1 lvl = hiEmptySlots S lvl := by
        unfold hiEmptySlots; simp only [hl3, hlL, and_self, ↓reduceDIte]
        rw [(hS1_eq lvl hl3 hlL (Nat.lt_succ_self lvl)).1]
      -- Partition `w` by its coset `c : Fin (2^{a_lvl})`!
      have hpart : (∑' w, p_w w * ∑' ar1, hiArenaPMF S1 f2 os1 ar1 * cont w ar1) =
          ∑ c : Fin (2 ^ (cfg.desc lvl).a),
            ∑' w, (if towerCoset cfg lvl w = c.val then p_w w else 0) *
              ∑' ar1, hiArenaPMF S1 f2 os1 ar1 * cont w ar1 := by
        rw [← ennreal_tsum_sum]
        refine tsum_congr fun w => ?_
        by_cases hpw : p_w w = 0
        · simp only [hpw, ite_self, zero_mul, Finset.sum_const_zero]
        · have hc_lt := towerCoset_lt G.hValid (by omega) hlL w
          rw [Finset.sum_eq_single ⟨towerCoset cfg lvl w, hc_lt⟩
            (fun c _ hne => by simp only [show towerCoset cfg lvl w ≠ c.val from fun h => hne (Fin.ext h.symm), ↓reduceIte, zero_mul])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte]
      rw [hpart]
      -- Each coset `c` has mass `Zp c = ∑' w, if coset w = c then p_w w else 0`, with `∑_c Zp c = 1`!
      have hZp_eq : ∀ c : Fin (2 ^ (cfg.desc lvl).a),
          ENNReal.ofReal (∑' w, if towerCoset cfg lvl w = c.val then pmfR p_w w else 0) =
          ∑' w, if towerCoset cfg lvl w = c.val then p_w w else 0 := fun c => by
        have hsum_c : Summable (fun w => if towerCoset cfg lvl w = c.val then pmfR p_w w else 0) :=
          (pmfR_summable p_w).of_nonneg_of_le (fun w => by split_ifs <;> [exact pmfR_nonneg p_w w; exact le_rfl])
            (fun w => by split_ifs <;> [exact le_rfl; exact pmfR_nonneg p_w w])
        rw [ENNReal.ofReal_tsum_of_nonneg (fun w => by split_ifs <;> [exact pmfR_nonneg p_w w; exact le_rfl]) hsum_c]
        exact tsum_congr fun w => by split_ifs <;> [exact pmfR_ofReal p_w w; exact ENNReal.ofReal_zero]
      have hsum_Zp : (∑ c : Fin (2 ^ (cfg.desc lvl).a),
          ENNReal.ofReal (∑' w, if towerCoset cfg lvl w = c.val then pmfR p_w w else 0)) = 1 := by
        simp_rw [hZp_eq]; rw [← ennreal_tsum_sum]
        calc (∑' w, ∑ c : Fin (2 ^ (cfg.desc lvl).a), if towerCoset cfg lvl w = c.val then p_w w else 0)
            = ∑' w, p_w w := tsum_congr fun w => by
                have hc_lt := towerCoset_lt G.hValid (by omega) hlL w
                rw [Finset.sum_eq_single ⟨towerCoset cfg lvl w, hc_lt⟩
                  (fun c _ hne => by simp only [show towerCoset cfg lvl w ≠ c.val from fun h => hne (Fin.ext h.symm), ↓reduceIte])
                  (fun h => absurd (Finset.mem_univ _) h)]
                simp only [↓reduceIte]
          _ = 1 := p_w.tsum_coe
      have hbad_sum : (∑ c : Fin (2 ^ (cfg.desc lvl).a),
            ∑' w, (if towerCoset cfg lvl w = c.val then p_w w else 0) *
              (if towerStoreCheck cfg lvl w then (0 : ℝ≥0∞) else 1)) ≤
          ENNReal.ofReal (G.K lvl * G.babaiTail lvl) := by
        rw [← ennreal_tsum_sum]
        have heq : (∑' w, ∑ c : Fin (2 ^ (cfg.desc lvl).a),
              (if towerCoset cfg lvl w = c.val then p_w w else 0) *
                (if towerStoreCheck cfg lvl w then (0 : ℝ≥0∞) else 1)) =
            ∑' w, p_w w * (if towerStoreCheck cfg lvl w then (0 : ℝ≥0∞) else 1) := by
          refine tsum_congr fun w => ?_
          have hc_lt := towerCoset_lt G.hValid (by omega) hlL w
          rw [Finset.sum_eq_single ⟨towerCoset cfg lvl w, hc_lt⟩
            (fun c _ hne => by simp only [show towerCoset cfg lvl w ≠ c.val from fun h => hne (Fin.ext h.symm), ↓reduceIte, zero_mul])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte]
        rw [heq]; exact G.badStore_prob_le (by omega) hlL hp_w
      -- Per-coset upper bound!
      let Mbound : ℝ≥0∞ := B + cBad * (G.hiBadRem S1 lvl + G.hiSlotCost lvl)
      have hper_c : ∀ c : Fin (2 ^ (cfg.desc lvl).a),
          (∑' w, (if towerCoset cfg lvl w = c.val then p_w w else 0) *
            ∑' ar1, hiArenaPMF S1 f2 os1 ar1 * cont w ar1) ≤
          cBad * (∑' w, (if towerCoset cfg lvl w = c.val then p_w w else 0) *
            (if towerStoreCheck cfg lvl w then (0 : ℝ≥0∞) else 1)) +
          ENNReal.ofReal (∑' w, if towerCoset cfg lvl w = c.val then pmfR p_w w else 0) * Mbound := fun c => by
        obtain ⟨hZp_pos, hcond_good⟩ := G.condCoset_isGood (by omega) hlL hp_w c
        set Zp := ∑' w, if towerCoset cfg lvl w = c.val then pmfR p_w w else 0
        set pc := condCosetPMF cfg lvl c.val p_w hZp_pos
        have hfac : ∀ g : (Fin cfg.m → ℤ) → ℝ≥0∞,
            (∑' w, (if towerCoset cfg lvl w = c.val then p_w w else 0) * g w) =
            ENNReal.ofReal Zp * ∑' w, pc w * g w :=
          tsum_condCoset_eq cfg lvl c.val p_w hZp_pos
        -- Branch on whether slot `(lvl, c)` in `S1` is empty (`false`) or occupied (`true`)!
        cases hocc : S1.occ lvl hl3 hlL c with
        | false =>
          let S2 : HiSkel cfg := hiSkelSet S1 lvl c true pc
          have hS2_eq_pmf : (hiArenaPMF S1 f2 os1).bind (fun ar1 =>
              pc.map fun w => ar1.setOneSlot lvl c.val (some w)) = hiArenaPMF S2 f2 os1 :=
            hiArenaPMF_set_some G.hValid.hLf4 f2 os1 hl3 hlL c S1 pc
          have hS1_none : ∀ ar1, hiArenaPMF S1 f2 os1 ar1 ≠ 0 → ar1.oneSlot lvl c.val = none :=
            hiArenaPMF_oneSlot_none_of_false G.hValid.hLf4 f2 os1 hl3 hlL c S1 hocc
          have hS2_valid : G.hiSkelValid S2 := fun l' h3' hL' c' hoc' => by
            dsimp only [S2, hiSkelSet] at hoc' ⊢
            by_cases h1 : l' = lvl
            · subst h1; simp only [↓reduceDIte] at hoc' ⊢
              by_cases h2 : c' = c
              · subst h2; rw [ite_eq_left rfl]; exact hcond_good
              · simp only [h2, ↓reduceIte] at hoc' ⊢; exact hS1 l' h3' hL' c' hoc'
            · simp only [h1, ↓reduceDIte] at hoc' ⊢; exact hS1 l' h3' hL' c' hoc'
          have hS2_emp : hiEmptySlots S2 lvl + 1 = hiEmptySlots S1 lvl := by
            unfold hiEmptySlots; simp only [hl3, hlL, and_self, ↓reduceDIte]
            have hset : (Finset.univ.filter fun x : Fin (2 ^ (cfg.desc lvl).a) => S1.occ lvl hl3 hlL x = false) =
                insert c (Finset.univ.filter fun x : Fin (2 ^ (cfg.desc lvl).a) => S2.occ lvl hl3 hlL x = false) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hxc : x = c
              · subst hxc; rw [hocc]; constructor
                · intro _; exact Or.inl rfl
                · intro _; rfl
              · have hs : S2.occ lvl hl3 hlL x = S1.occ lvl hl3 hlL x := by
                  dsimp only [S2, hiSkelSet]; rw [dite_eq_left rfl, ite_eq_right hxc]
                rw [hs]; exact ⟨Or.inr, fun h => h.resolve_left hxc⟩
            have hnot : c ∉ Finset.univ.filter fun x : Fin (2 ^ (cfg.desc lvl).a) => S2.occ lvl hl3 hlL x = false := by
              rw [Finset.mem_filter]; intro ⟨_, h⟩
              dsimp only [S2, hiSkelSet] at h; rw [dite_eq_left rfl, ite_eq_left rfl] at h
              exact Bool.noConfusion h
            rw [hset, Finset.card_insert_of_notMem hnot]
          have hemp_lt : hiEmptySlots S2 lvl < hiEmptySlots S lvl := by omega
          have hS2_rem : G.hiBadUnit lvl + G.hiBadRem S2 lvl = G.hiBadRem S1 lvl + G.hiSlotCost lvl := by
            have hrem_hi : G.hiBadRem S2 (lvl + 1) = G.hiBadRem S1 (lvl + 1) := by
              unfold hiBadRem; refine Finset.sum_congr rfl fun l' hl' => ?_
              have hne : l' ≠ lvl := by have := (Finset.mem_Icc.mp hl').1; omega
              congr 2; unfold hiEmptySlots; split_ifs with h3L
              · congr 1; ext x; simp only [S2, hiSkelSet, hne, ↓reduceDIte]
              · rfl
            rw [G.hiBadRem_split S2 hlL, G.hiBadRem_split S1 hlL, hrem_hi, ← hS2_emp,
                Nat.cast_add, Nat.cast_one, G.hiBadUnit_eq_two_slotCost hlL]
            ring
          have hrew : (∑' w, pc w * ∑' ar1, hiArenaPMF S1 f2 os1 ar1 * cont w ar1) =
              cBad * (∑' w, pc w * (if towerStoreCheck cfg lvl w then (0 : ℝ≥0∞) else 1)) +
              ∑' ar2, hiArenaPMF S2 f2 os1 ar2 *
                ∑' r2, G.idealSample lvl ar2 r2 * (cBad * (r2.badStore : ℝ≥0∞) + Φ r2.w r2.ar) := by
            have hsplit_c : (∑' w, pc w * ∑' ar1, hiArenaPMF S1 f2 os1 ar1 * cont w ar1) =
                cBad * (∑' w, pc w * (if towerStoreCheck cfg lvl w then (0 : ℝ≥0∞) else 1)) +
                ∑' w, pc w * ∑' ar1, hiArenaPMF S1 f2 os1 ar1 *
                  ∑' r2, G.idealSample lvl (ar1.setOneSlot lvl c.val (some w)) r2 *
                    (cBad * (r2.badStore : ℝ≥0∞) + Φ r2.w r2.ar) := by
              rw [← ENNReal.tsum_mul_left, ← tsum_add]
              refine tsum_congr fun w => ?_
              by_cases hpw : pc w = 0
              · simp only [hpw, zero_mul, mul_zero, add_zero]
              · have hwc := (hcond_good.1 w hpw).2
                have hinner : (∑' ar1, hiArenaPMF S1 f2 os1 ar1 * cont w ar1) =
                    cBad * (if towerStoreCheck cfg lvl w then (0 : ℝ≥0∞) else 1) +
                    ∑' ar1, hiArenaPMF S1 f2 os1 ar1 *
                      ∑' r2, G.idealSample lvl (ar1.setOneSlot lvl c.val (some w)) r2 *
                        (cBad * (r2.badStore : ℝ≥0∞) + Φ r2.w r2.ar) := by
                  have hterm : ∀ ar1, hiArenaPMF S1 f2 os1 ar1 * cont w ar1 =
                      hiArenaPMF S1 f2 os1 ar1 * (cBad * (if towerStoreCheck cfg lvl w then (0 : ℝ≥0∞) else 1)) +
                      hiArenaPMF S1 f2 os1 ar1 * ∑' r2, G.idealSample lvl (ar1.setOneSlot lvl c.val (some w)) r2 *
                        (cBad * (r2.badStore : ℝ≥0∞) + Φ r2.w r2.ar) := fun ar1 => by
                    by_cases har1 : hiArenaPMF S1 f2 os1 ar1 = 0
                    · simp only [har1, zero_mul, add_zero]
                    · have hnone := hS1_none ar1 har1
                      dsimp only [cont]; rw [hwc, hnone, mul_add]
                  simp_rw [hterm]
                  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
                rw [hinner, mul_add]; ring
            rw [hsplit_c]; congr 1
            rw [← hS2_eq_pmf]
            let g2 : TowerArenaState cfg.m → ℝ≥0∞ := fun a =>
              ∑' r2, G.idealSample lvl a r2 * (cBad * (r2.badStore : ℝ≥0∞) + Φ r2.w r2.ar)
            change (∑' w, pc w * ∑' ar1, hiArenaPMF S1 f2 os1 ar1 * g2 (ar1.setOneSlot lvl c.val (some w))) =
              ∑' ar2, ((hiArenaPMF S1 f2 os1).bind fun ar1 => pc.map fun w => ar1.setOneSlot lvl c.val (some w)) ar2 * g2 ar2
            symm
            classical
            calc (∑' ar2, ((hiArenaPMF S1 f2 os1).bind fun ar1 => pc.map fun w => ar1.setOneSlot lvl c.val (some w)) ar2 * g2 ar2)
                = ∑' ar2, ∑' ar1, hiArenaPMF S1 f2 os1 ar1 *
                    ((∑' w, if ar2 = ar1.setOneSlot lvl c.val (some w) then pc w else 0) * g2 ar2) :=
                  tsum_congr fun ar2 => by
                    rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
                    exact tsum_congr fun ar1 => by rw [PMF.map_apply, mul_assoc]
              _ = ∑' ar1, ∑' ar2, ∑' w, hiArenaPMF S1 f2 os1 ar1 *
                    ((if ar2 = ar1.setOneSlot lvl c.val (some w) then pc w else 0) * g2 ar2) := by
                  rw [tsum_comm]; exact tsum_congr fun ar1 => tsum_congr fun ar2 => by
                    rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
              _ = ∑' ar1, ∑' w, hiArenaPMF S1 f2 os1 ar1 * (pc w * g2 (ar1.setOneSlot lvl c.val (some w))) :=
                  tsum_congr fun ar1 => by
                    rw [tsum_comm]; exact tsum_congr fun w => by
                      rw [tsum_eq_single (ar1.setOneSlot lvl c.val (some w))
                        (fun a ha => by rw [ite_eq_right ha, zero_mul, mul_zero])]
                      rw [ite_eq_left rfl]
              _ = ∑' w, pc w * ∑' ar1, hiArenaPMF S1 f2 os1 ar1 * g2 (ar1.setOneSlot lvl c.val (some w)) := by
                  rw [tsum_comm]; exact tsum_congr fun w => by
                    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun ar1 => by ring
          rw [hfac, hfac, hrew, mul_add]
          have hih2 : (∑' ar2, hiArenaPMF S2 f2 os1 ar2 *
                ∑' r2, G.idealSample lvl ar2 r2 * (cBad * (r2.badStore : ℝ≥0∞) + Φ r2.w r2.ar)) ≤ Mbound := by
            dsimp only [Mbound]; rw [← hS2_rem]
            refine ih (cfg.L_f + 1 - lvl, hiEmptySlots S2 lvl)
              (by rw [← hpair]; exact Prod.Lex.right _ hemp_lt) lvl hl3 hlTop S2 rfl hS2_valid Φ B ?_
            intro S' hS' hS'_eq p' hp'
            refine hB S' hS' (fun l' h3' hL' hlt => ?_) p' hp'
            have h1 := hS'_eq l' h3' hL' hlt
            have h2 := hS1_eq l' h3' hL' (by omega)
            have hne : l' ≠ lvl := by omega
            dsimp only [S2, hiSkelSet] at h1; simp only [hne, ↓reduceDIte] at h1
            exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
          rw [← mul_assoc, mul_comm (ENNReal.ofReal Zp) cBad, mul_assoc]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hih2 zero_le)
        | true =>
          let S2 : HiSkel cfg := hiSkelSet S1 lvl c false (S1.ds lvl hl3 hlL c)
          have hS1_extract : hiArenaPMF S1 f2 os1 =
              (hiArenaPMF S2 f2 os1).bind fun ar2 =>
                (S1.ds lvl hl3 hlL c).map fun wOld => ar2.setOneSlot lvl c.val (some wOld) := by
            have h := hiArenaPMF_set_some G.hValid.hLf4 f2 os1 hl3 hlL c S2 (S1.ds lvl hl3 hlL c)
            have hEqS1 : hiSkelSet S2 lvl c true (S1.ds lvl hl3 hlL c) = S1 := by
              have h1 : hiSkelSet S2 lvl c true (S1.ds lvl hl3 hlL c) =
                  hiSkelSet S1 lvl c true (S1.ds lvl hl3 hlL c) := by
                dsimp only [S2, hiSkelSet]; congr 1
                · funext l' h3' hL' c'
                  by_cases hl : l' = lvl
                  · subst hl; rw [dite_eq_left rfl, dite_eq_left rfl]; by_cases hc : c' = c
                    · subst hc; rw [ite_eq_left rfl, dite_eq_left rfl, ite_eq_left rfl]
                    · rw [ite_eq_right hc, dite_eq_left rfl, ite_eq_right hc, ite_eq_right hc]
                  · rw [dite_eq_right hl, dite_eq_right hl, dite_eq_right hl]
                · funext l' h3' hL' c'
                  by_cases hl : l' = lvl
                  · subst hl; rw [dite_eq_left rfl, dite_eq_left rfl]
                    by_cases hc : c' = c
                    · subst hc; rw [ite_eq_left rfl, ite_eq_left rfl]
                    · rw [ite_eq_right hc, ite_eq_right hc]
                  · rw [dite_eq_right hl, dite_eq_right hl]
              rw [h1, ← hocc, hiSkelSet_self S1 hl3 hlL c]
            rw [hEqS1] at h; exact h.symm
          have hS2_occ : S2.occ lvl hl3 hlL c = false := by
            dsimp only [S2, hiSkelSet]; rw [dite_eq_left rfl, ite_eq_left rfl]
          have hS2_none : ∀ ar2, hiArenaPMF S2 f2 os1 ar2 ≠ 0 → ar2.oneSlot lvl c.val = none :=
            hiArenaPMF_oneSlot_none_of_false G.hValid.hLf4 f2 os1 hl3 hlL c S2 hS2_occ
          have hS2_valid : G.hiSkelValid S2 := fun l' h3' hL' c' hoc' => by
            dsimp only [S2, hiSkelSet] at hoc' ⊢
            by_cases h1 : l' = lvl
            · subst h1; simp only [↓reduceDIte] at hoc'
              by_cases h2 : c' = c
              · subst h2; simp only [↓reduceIte, Bool.false_eq_true] at hoc'
              · rw [dite_eq_left rfl, ite_eq_right h2]
                rw [ite_eq_right h2] at hoc'
                exact hS1 l' h3' hL' c' hoc'
            · rw [dite_eq_right h1] at hoc' ⊢; exact hS1 l' h3' hL' c' hoc'
          have hS2_emp : hiEmptySlots S2 lvl = hiEmptySlots S1 lvl + 1 := by
            unfold hiEmptySlots; simp only [hl3, hlL, and_self, ↓reduceDIte]
            have hset : (Finset.univ.filter fun x : Fin (2 ^ (cfg.desc lvl).a) => S2.occ lvl hl3 hlL x = false) =
                insert c (Finset.univ.filter fun x : Fin (2 ^ (cfg.desc lvl).a) => S1.occ lvl hl3 hlL x = false) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S2, hiSkelSet, ↓reduceDIte]
              by_cases hxc : x = c
              · subst hxc; simp only [↓reduceIte, true_or]
              · simp only [hxc, ↓reduceIte, false_or]
            have hnot : c ∉ Finset.univ.filter fun x : Fin (2 ^ (cfg.desc lvl).a) => S1.occ lvl hl3 hlL x = false := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hocc, Bool.true_eq_false, not_false_eq_true]
            rw [hset, Finset.card_insert_of_notMem hnot]
          have hS2_rem : G.hiBadRem S2 lvl = G.hiBadRem S1 lvl + G.hiSlotCost lvl := by
            have hrem_hi : G.hiBadRem S2 (lvl + 1) = G.hiBadRem S1 (lvl + 1) := by
              unfold hiBadRem; refine Finset.sum_congr rfl fun l' hl' => ?_
              have hne : l' ≠ lvl := by have := (Finset.mem_Icc.mp hl').1; omega
              congr 2; unfold hiEmptySlots; split_ifs with h3L
              · congr 1; ext x; simp only [S2, hiSkelSet, hne, ↓reduceDIte]
              · rfl
            rw [G.hiBadRem_split S2 hlL, G.hiBadRem_split S1 hlL, hrem_hi, hS2_emp, Nat.cast_add, Nat.cast_one]
            ring
          have hcomb_raw := G.combPMF_isGood hl3 hlL c hcond_good (hS1 lvl hl3 hlL c hocc)
          have hcomb_good : G.IsGoodLvlDist (lvl - 1) (G.K (lvl - 1)) (combPMF pc (S1.ds lvl hl3 hlL c)) :=
            ⟨hcomb_raw.1, hcomb_raw.2.mono (G.hK_step lvl hl3 hlL)⟩
          have hrew : (∑' w, pc w * ∑' ar1, hiArenaPMF S1 f2 os1 ar1 * cont w ar1) =
              ∑' z, combPMF pc (S1.ds lvl hl3 hlL c) z * ∑' ar2, hiArenaPMF S2 f2 os1 ar2 * Φ z ar2 := by
            rw [hS1_extract]
            have hlhs : (∑' w, pc w * ∑' ar1, ((hiArenaPMF S2 f2 os1).bind fun ar2 =>
                (S1.ds lvl hl3 hlL c).map fun wOld => ar2.setOneSlot lvl c.val (some wOld)) ar1 * cont w ar1) =
                ∑' w, pc w * ∑' wOld, S1.ds lvl hl3 hlL c wOld *
                  ∑' ar2, hiArenaPMF S2 f2 os1 ar2 * Φ (fun j => (w j + wOld j) / 2) ar2 := by
              refine tsum_congr fun w => ?_
              by_cases hpw : pc w = 0
              · rw [hpw, zero_mul, zero_mul]
              · refine congrArg (pc w * ·) ?_
                classical
                have hwc := (hcond_good.1 w hpw).2
                simp_rw [PMF.bind_apply, PMF.map_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
                rw [tsum_comm]
                have hinner : ∀ ar2, (∑' ar1, hiArenaPMF S2 f2 os1 ar2 *
                    ((∑' wOld, if ar1 = ar2.setOneSlot lvl c.val (some wOld) then S1.ds lvl hl3 hlL c wOld else 0) * cont w ar1)) =
                    ∑' wOld, S1.ds lvl hl3 hlL c wOld * (hiArenaPMF S2 f2 os1 ar2 * Φ (fun j => (w j + wOld j) / 2) ar2) := fun ar2 => by
                  by_cases har2 : hiArenaPMF S2 f2 os1 ar2 = 0
                  · simp only [har2, zero_mul, mul_zero, tsum_zero]
                  · have hnone := hS2_none ar2 har2
                    trans (∑' ar1, ∑' wOld, hiArenaPMF S2 f2 os1 ar2 *
                      ((if ar1 = ar2.setOneSlot lvl c.val (some wOld) then S1.ds lvl hl3 hlL c wOld else 0) * cont w ar1))
                    · exact tsum_congr fun ar1 => by rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
                    rw [tsum_comm]
                    refine tsum_congr fun wOld => ?_
                    rw [tsum_eq_single (ar2.setOneSlot lvl c.val (some wOld))
                      (fun a ha => by rw [ite_eq_right ha, zero_mul, mul_zero])]
                    rw [ite_eq_left rfl]
                    have hcont : cont w (ar2.setOneSlot lvl c.val (some wOld)) = Φ (fun j => (w j + wOld j) / 2) ar2 := by
                      dsimp only [cont]; rw [hwc]
                      have hget : (ar2.setOneSlot lvl c.val (some wOld)).oneSlot lvl c.val = some wOld := by
                        unfold TowerArenaState.setOneSlot; simp only [and_self, ↓reduceIte]
                      rw [hget]
                      have hclr : (ar2.setOneSlot lvl c.val (some wOld)).setOneSlot lvl c.val none = ar2 := by
                        refine towerArena_ext (fun l' c' => ?_) (fun _ _ => rfl)
                        unfold TowerArenaState.setOneSlot; dsimp only
                        split_ifs with h1
                        · rw [h1.1, h1.2, hnone]
                        · rfl
                      rw [hclr]
                    rw [hcont]; ring
                have hinner_eq : (∑' ar2, ∑' ar1, (∑' wOld, hiArenaPMF S2 f2 os1 ar2 *
                    if ar1 = ar2.setOneSlot lvl c.val (some wOld) then S1.ds lvl hl3 hlL c wOld else 0) * cont w ar1) =
                    ∑' ar2, ∑' wOld, S1.ds lvl hl3 hlL c wOld * (hiArenaPMF S2 f2 os1 ar2 * Φ (fun j => (w j + wOld j) / 2) ar2) :=
                  tsum_congr fun ar2 => by
                    rw [← hinner ar2]; exact tsum_congr fun ar1 => by rw [ENNReal.tsum_mul_left, mul_assoc]
                rw [hinner_eq, tsum_comm]
            rw [hlhs]; unfold combPMF
            let gΦ : (Fin cfg.m → ℤ) → ℝ≥0∞ := fun z => ∑' ar2, hiArenaPMF S2 f2 os1 ar2 * Φ z ar2
            change (∑' w, pc w * ∑' wOld, S1.ds lvl hl3 hlL c wOld * gΦ (fun j => (w j + wOld j) / 2)) =
              ∑' z, (pc.bind fun w => (S1.ds lvl hl3 hlL c).map fun wOld j => (w j + wOld j) / 2) z * gΦ z
            symm
            calc (∑' z, (pc.bind fun w => (S1.ds lvl hl3 hlL c).map fun wOld j => (w j + wOld j) / 2) z * gΦ z)
                = ∑' z, ∑' w, pc w * ((∑' wOld, if z = fun j => (w j + wOld j) / 2 then S1.ds lvl hl3 hlL c wOld else 0) * gΦ z) :=
                  tsum_congr fun z => by
                    rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
                    exact tsum_congr fun w => by
                      rw [PMF.map_apply, mul_assoc]
                      exact congrArg (fun x => pc w * (x * gΦ z)) (tsum_congr fun a => by
                        by_cases h : z = fun j => (w j + a j) / 2 <;> simp only [h, ↓reduceIte])
              _ = ∑' w, ∑' z, ∑' wOld, pc w * ((if z = fun j => (w j + wOld j) / 2 then S1.ds lvl hl3 hlL c wOld else 0) * gΦ z) := by
                  rw [tsum_comm]; exact tsum_congr fun w => tsum_congr fun z => by
                    rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
              _ = ∑' w, pc w * ∑' wOld, S1.ds lvl hl3 hlL c wOld * gΦ (fun j => (w j + wOld j) / 2) :=
                  tsum_congr fun w => by
                    rw [tsum_comm, ← ENNReal.tsum_mul_left]; exact tsum_congr fun wOld => by
                      rw [tsum_eq_single (fun j => (w j + wOld j) / 2)
                        (fun z hz => by rw [ite_eq_right hz, zero_mul, mul_zero])]
                      rw [ite_eq_left rfl]
          rw [hfac, hrew]
          have hB2 : (∑' z, combPMF pc (S1.ds lvl hl3 hlL c) z * ∑' ar2, hiArenaPMF S2 f2 os1 ar2 * Φ z ar2) ≤ Mbound := by
            dsimp only [Mbound]; rw [← hS2_rem]
            refine hB S2 hS2_valid (fun l' h3' hL' hlt => ?_) _ hcomb_good
            have hne : l' ≠ lvl := by omega
            have h2 := hS1_eq l' h3' hL' (by omega)
            dsimp only [S2, hiSkelSet] at *; simp only [hne, ↓reduceDIte]; exact h2
          exact le_add_left (mul_le_mul_of_nonneg_left hB2 zero_le)
      calc (∑ c : Fin (2 ^ (cfg.desc lvl).a),
              ∑' w, (if towerCoset cfg lvl w = c.val then p_w w else 0) *
                ∑' ar1, hiArenaPMF S1 f2 os1 ar1 * cont w ar1)
          ≤ ∑ c : Fin (2 ^ (cfg.desc lvl).a),
              (cBad * (∑' w, (if towerCoset cfg lvl w = c.val then p_w w else 0) *
                (if towerStoreCheck cfg lvl w then (0 : ℝ≥0∞) else 1)) +
               ENNReal.ofReal (∑' w, if towerCoset cfg lvl w = c.val then pmfR p_w w else 0) * Mbound) :=
            Finset.sum_le_sum fun c _ => hper_c c
        _ = cBad * (∑ c : Fin (2 ^ (cfg.desc lvl).a),
              ∑' w, (if towerCoset cfg lvl w = c.val then p_w w else 0) *
                (if towerStoreCheck cfg lvl w then (0 : ℝ≥0∞) else 1)) +
            (∑ c : Fin (2 ^ (cfg.desc lvl).a),
              ENNReal.ofReal (∑' w, if towerCoset cfg lvl w = c.val then pmfR p_w w else 0)) * Mbound := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ cBad * ENNReal.ofReal (G.K lvl * G.babaiTail lvl) + 1 * Mbound := by
            rw [hsum_Zp]
            exact add_le_add (mul_le_mul_of_nonneg_left hbad_sum zero_le) le_rfl
        _ = B1 + cBad * G.hiBadRem S1 (lvl + 1) := by
            rw [one_mul]; dsimp only [Mbound, B1]
            rw [G.hiBadRem_split S1 hlL, hS1_emp, Nat.cast_add, Nat.cast_one]; ring

-- =====================================================================
-- Section 2: Two-Stream FIFO-2 Unconditioned Bounds (`l = 2`)
-- =====================================================================

/-- Two-stream FIFO unconditioned distribution theorem at `l = 2` (sole FIFO level under 1-FIFO). -/
theorem fifo_uncond_core (l : ℕ) (hl : l = 2) {K_d K_s : ℝ} (hKs_ge1 : 1 ≤ K_s)
    {p_d : PMF (Fin cfg.m → ℤ)} (hpd : G.IsGoodLvlDist l K_d p_d)
    (p_s : Fin (2 ^ (cfg.desc l).a) → PMF (Fin cfg.m → ℤ))
    (hps : ∀ c, G.IsGoodCosetDist l (by omega) (by have := G.hValid.hLf4; omega) c K_s (p_s c)) :
    let hl1 : 1 ≤ l := by omega
    let hlL : l ≤ cfg.L_f := by have := G.hValid.hLf4; omega
    let p_out : PMF (Fin cfg.m → ℤ) := p_d.bind fun w =>
      let c := towerCoset cfg l w
      if hc : c < 2 ^ (cfg.desc l).a then (p_s ⟨c, hc⟩).map fun wOld j => (w j + wOld j) / 2
      else PMF.pure 0
    let f_l : ℝ := ((1 + G.enum l) / (1 - G.enum l)) * ((1 + G.eden l) / (1 - G.eden l))
    let q_fifo : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → ℝ := fun z =>
      (gaussianRho (G.s (l - 1)) (G.emb z.val) / G.Z l) *
      ∑ c : Fin (2 ^ (cfg.desc l).a),
        (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
          gaussianRho (G.s (l - 1)) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j) - G.emb z.val)) /
        (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
          gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j)))
    (∀ w, p_out w ≠ 0 → cfg.lvlMem l w) ∧
    G.IsGoodLvlDist (l - 1) (K_d * K_s ^ 2 * f_l) p_out ∧
    (∀ z, (1 / f_l) * (gaussianRho (G.s (l - 1)) (G.emb z.val) / G.Z (l - 1)) ≤ q_fifo z ∧
          q_fifo z ≤ f_l * (gaussianRho (G.s (l - 1)) (G.emb z.val) / G.Z (l - 1))) ∧
    (∀ (c_lo c_hi : ℝ), 0 < c_lo →
      (∀ w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w},
        c_lo * (gaussianRho (G.s l) (G.emb w.val) / G.Z l) ≤ pmfR p_d w.val ∧
        pmfR p_d w.val ≤ c_hi * (gaussianRho (G.s l) (G.emb w.val) / G.Z l)) →
      ∀ z, (c_lo / K_s) * q_fifo z ≤ pmfR p_out z.val ∧ pmfR p_out z.val ≤ (c_hi * K_s) * q_fifo z) := by
  intro hl1 hlL p_out f_l q_fifo
  have hLf4 := G.hValid.hLf4
  have hlm1_eq : l - 1 + 1 = l := by omega
  have hlm1_lt : l - 1 < cfg.L_f := by omega
  have hsl : G.s l = Real.sqrt 2 * G.s (l - 1) := by
    have h := G.hs_step (l - 1) hlm1_lt; rwa [hlm1_eq] at h
  have hrepM : ∀ c, cfg.lvlMem l (G.rep l hl1 hlL c) := fun c => G.hLvlMono l hl1 hlL _ (G.hrep_mem l hl1 hlL c)
  let embM : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → (Fin cfg.m → ℝ) := fun z => G.emb z.val
  let embC : Fin (2 ^ (cfg.desc l).a) → {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → (Fin cfg.m → ℝ) :=
    fun c u => G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j)
  let pairPartner : Fin (2 ^ (cfg.desc l).a) → {w : Fin cfg.m → ℤ // cfg.lvlMem l w} →
      {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → {w : Fin cfg.m → ℤ // cfg.lvlMem l w} := fun c z u =>
    ⟨fun j => z.val j - G.rep l hl1 hlL c j - u.val j, by
      have hz : cfg.lvlMem (l - 1 + 1) z.val := by rw [hlm1_eq]; exact z.property
      have hr : cfg.lvlMem (l - 1 + 1) (G.rep l hl1 hlL c) := by rw [hlm1_eq]; exact hrepM c
      have hu : cfg.lvlMem (l - 1 + 1) u.val := by rw [hlm1_eq]; exact u.property
      have hsub := G.hLvlSub (l - 1) (by omega) _ u.val (G.hLvlSub (l - 1) (by omega) z.val _ hz hr) hu
      rwa [hlm1_eq] at hsub⟩
  have hpair : ∀ c z u, embC c u + embC c (pairPartner c z u) = (2 : ℝ) • embM z := fun c z u => by
    dsimp only [embC, embM, pairPartner]; rw [← G.hemb_add, ← G.hemb_two]
    exact congrArg G.emb (funext fun j => by ring)
  let p_dem_u : Fin (2 ^ (cfg.desc l).a) → {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → ℝ :=
    fun c u => pmfR p_d (fun j => G.rep l hl1 hlL c j + 2 * u.val j)
  let p_sup_u : Fin (2 ^ (cfg.desc l).a) → {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → ℝ :=
    fun c u => pmfR (p_s c) (fun j => G.rep l hl1 hlL c j + 2 * u.val j)
  have hps_pt : ∀ c u,
      (1 / K_s) * (gaussianRho (Real.sqrt 2 * G.s (l - 1)) (embC c u) /
        (∑' v : {w : Fin cfg.m → ℤ // cfg.lvlMem l w}, gaussianRho (Real.sqrt 2 * G.s (l - 1)) (embC c v))) ≤ p_sup_u c u ∧
      p_sup_u c u ≤ K_s * (gaussianRho (Real.sqrt 2 * G.s (l - 1)) (embC c u) /
        (∑' v : {w : Fin cfg.m → ℤ // cfg.lvlMem l w}, gaussianRho (Real.sqrt 2 * G.s (l - 1)) (embC c v))) := fun c u => by
    rw [← hsl]
    have hsm_q := (G.hsmooth_den l hl c).1
    have hRc_pos : 0 < ∑' v : {w : Fin cfg.m → ℤ // cfg.lvlMem l w}, gaussianRho (G.s l) (embC c v) :=
      lt_of_lt_of_le (mul_pos (G.hVden_pos l hl) (by linarith only [(G.heden_bds l hl).2]))
        (G.hsmooth_den l hl c).2.1
    have hq_one : (∑' v, gaussianRho (G.s l) (embC c v) / (∑' u', gaussianRho (G.s l) (embC c u'))) = 1 := by
      rw [tsum_div_const, div_self hRc_pos.ne']
    let f : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → (Fin cfg.m → ℤ) :=
      fun v j => G.rep l hl1 hlL c j + 2 * v.val j
    have hinj : Function.Injective f := fun u1 u2 heq =>
      Subtype.ext <| funext fun j => by have := congrFun heq j; dsimp only [f] at this; omega
    have hp_sum : Summable (p_sup_u c) := (pmfR_summable (p_s c)).comp_injective hinj
    have hp_one : (∑' v, p_sup_u c v) = 1 := by
      have hsub : Function.support (pmfR (p_s c)) ⊆ Set.range f := fun w hw => by
        have hne : p_s c w ≠ 0 := fun h0 => hw (by unfold pmfR; rw [h0, ENNReal.toReal_zero])
        have h1 := (hps c).1 w hne
        obtain ⟨v, hv, _⟩ := G.hcos_rep l hl1 hlL c w h1.1 h1.2
        exact ⟨v, funext fun j => (hv j).symm⟩
      calc (∑' v, p_sup_u c v) = ∑' w : Set.range f, pmfR (p_s c) w.val :=
            Equiv.tsum_eq (Equiv.ofInjective f hinj) fun w => pmfR (p_s c) w.val
        _ = ∑' w, pmfR (p_s c) w := tsum_subtype_eq_of_support_subset hsub
        _ = 1 := pmfR_tsum_eq_one (p_s c)
    exact (hps c).2.pointwise_bounds (fun _ => div_nonneg (gaussianRho_pos _ _).le hRc_pos.le)
      hp_sum (hsm_q.div_const _) hp_one hq_one u
  have hK_d_prod : DensityRatioBound (fun x : Fin (2 ^ (cfg.desc l).a) × {w : Fin cfg.m → ℤ // cfg.lvlMem l w} => p_dem_u x.1 x.2)
      (fun x => gaussianRho (Real.sqrt 2 * G.s (l - 1)) (embC x.1 x.2) / G.Z l) K_d := by
    obtain ⟨a, b, ha, hab, hKb, hpt⟩ := hpd.2
    refine ⟨a, b, ha, hab, hKb, fun x => ?_⟩
    rw [← hsl]; exact hpt ⟨_, (G.hrep_shift l hl1 hlL x.1 x.2).1⟩
  have hsum_pair : ∀ c z, Summable (fun u => p_dem_u c u * p_sup_u c (pairPartner c z u)) := fun c z => by
    let f : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → (Fin cfg.m → ℤ) :=
      fun v j => G.rep l hl1 hlL c j + 2 * v.val j
    have hinj : Function.Injective f := fun u1 u2 heq =>
      Subtype.ext <| funext fun j => by have := congrFun heq j; dsimp only [f] at this; omega
    exact ((pmfR_summable p_d).comp_injective hinj).of_nonneg_of_le
      (fun u => mul_nonneg (pmfR_nonneg _ _) (pmfR_nonneg _ _))
      (fun u => mul_le_of_le_one_right (pmfR_nonneg _ _)
        (by unfold p_sup_u pmfR; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact (p_s c).coe_le_one _)))
  have htwo := twoStreamFifo_K_step_two embM embC pairPartner hpair
    (G.hs_pos (l - 1) (by omega)) (G.hZ_pos l hlL) (G.hZ_pos (l - 1) (by omega))
    (G.hVden_pos l hl) (G.hVnum_pos l hl)
    (G.heden_bds l hl).1 (G.heden_bds l hl).2
    (G.henum_bds l hl).1 (G.henum_bds l hl).2
    hK_d_prod hps_pt hKs_ge1 hsum_pair (fun c z => (G.hsmooth_num l hl z).1 c)
    (fun c => by rw [← hsl]; exact (G.hsmooth_den l hl c).2)
    (fun z => (G.hsmooth_num l hl z).2)
  have hsupp_out : ∀ w, p_out w ≠ 0 → cfg.lvlMem l w := fun w hw => by
    dsimp only [p_out] at hw
    rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hw
    rcases hw with ⟨w1, hw1, hw2⟩
    have h1 := hpd.1 w1 ((PMF.mem_support_iff _ _).mp hw1)
    have hc_lt := towerCoset_lt G.hValid hl1 hlL w1
    simp only [hc_lt, ↓reduceDIte, PMF.mem_support_map_iff] at hw2
    rcases hw2 with ⟨wOld, hwOld, rfl⟩
    have h2 := (hps ⟨towerCoset cfg l w1, hc_lt⟩).1 wOld ((PMF.mem_support_iff _ _).mp hwOld)
    have hphi : flagPhiBits cfg.m (cfg.flagTbl l) w1 (cfg.desc l).cShift (cfg.desc l).loBits (cfg.desc l).hiStart =
        flagPhiBits cfg.m (cfg.flagTbl l) wOld (cfg.desc l).cShift (cfg.desc l).loBits (cfg.desc l).hiStart :=
      BitVec.eq_of_toNat_eq h2.2.symm
    exact G.hValid.hLvlComb l hl1 hlL w1 wOld h1 h2.1 hphi
  have hdens_out : ∀ z : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
      pmfR p_out z.val = ∑ c : Fin (2 ^ (cfg.desc l).a), ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
        p_dem_u c u * p_sup_u c (pairPartner c z u) := fun z => by
    have hpmf : p_out z.val = ∑ c : Fin (2 ^ (cfg.desc l).a), ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
        p_d (fun j => G.rep l hl1 hlL c j + 2 * u.val j) *
        p_s c (fun j => G.rep l hl1 hlL c j + 2 * (pairPartner c z u).val j) := by
      classical
      dsimp only [p_out]; rw [PMF.bind_apply]
      have hpart : (∑' w1, p_d w1 * (if hc : towerCoset cfg l w1 < 2 ^ (cfg.desc l).a then
            (p_s ⟨towerCoset cfg l w1, hc⟩).map fun wOld j => (w1 j + wOld j) / 2 else PMF.pure 0) z.val) =
          ∑ c : Fin (2 ^ (cfg.desc l).a), ∑' w1,
            if cfg.lvlMem (l + 1) w1 ∧ towerCoset cfg l w1 = c.val then
              p_d w1 * p_s c (fun j => 2 * z.val j - w1 j)
            else 0 := by
        rw [← ennreal_tsum_sum]; refine tsum_congr fun w1 => ?_
        by_cases hdw1 : p_d w1 = 0
        · simp only [hdw1, zero_mul, ite_self, Finset.sum_const_zero]
        · have hm1 := hpd.1 w1 hdw1
          have hc_lt := towerCoset_lt G.hValid hl1 hlL w1
          simp only [hc_lt, ↓reduceDIte, PMF.map_apply]
          rw [Finset.sum_eq_single ⟨towerCoset cfg l w1, hc_lt⟩
                (fun c _ hne => by simp only [show ¬(cfg.lvlMem (l + 1) w1 ∧ towerCoset cfg l w1 = c.val) from fun h => hne (Fin.ext h.2.symm), ↓reduceIte])
                (fun h => absurd (Finset.mem_univ _) h)]
          simp only [hm1, and_self, ↓reduceIte]
          refine congrArg (p_d w1 * ·) ?_
          rw [tsum_eq_single (fun j => 2 * z.val j - w1 j)]
          · by_cases hps0 : p_s ⟨towerCoset cfg l w1, hc_lt⟩ (fun j => 2 * z.val j - w1 j) = 0
            · simp only [hps0, ite_self]
            · have hfun : z.val = (fun j => (w1 j + (2 * z.val j - w1 j)) / 2) := funext fun j => by omega
              rw [ite_eq_left hfun]
          · intro wOld hne; split_ifs with hz
            · by_contra hps0
              have h2 := (hps ⟨towerCoset cfg l w1, hc_lt⟩).1 wOld hps0
              obtain ⟨u1, hu1, _⟩ := G.hcos_rep l hl1 hlL ⟨towerCoset cfg l w1, hc_lt⟩ w1 hm1 rfl
              obtain ⟨u2, hu2, _⟩ := G.hcos_rep l hl1 hlL ⟨towerCoset cfg l w1, hc_lt⟩ wOld h2.1 h2.2
              exact hne (funext fun j => by have := congrFun hz j; have := hu1 j; have := hu2 j; omega)
            · rfl
      rw [hpart]; refine Finset.sum_congr rfl fun c _ => ?_
      let f : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → (Fin cfg.m → ℤ) :=
        fun u j => G.rep l hl1 hlL c j + 2 * u.val j
      have hinj : Function.Injective f := fun u1 u2 heq =>
        Subtype.ext <| funext fun j => by have := congrFun heq j; dsimp only [f] at this; omega
      rw [← tsum_subtype_eq_of_support_subset (s := Set.range f)]
      · rw [← Equiv.tsum_eq (Equiv.ofInjective f hinj)]
        refine tsum_congr fun u => ?_
        have hsh := G.hrep_shift l hl1 hlL c u
        simp only [Equiv.ofInjective_apply, f, hsh, and_self, ↓reduceIte]
        congr 2; funext j; dsimp only [pairPartner]; ring
      · intro w1 hw1; simp only [Function.mem_support, ne_eq] at hw1
        by_cases h : cfg.lvlMem (l + 1) w1 ∧ towerCoset cfg l w1 = c.val
        · obtain ⟨u, hu, _⟩ := G.hcos_rep l hl1 hlL c w1 h.1 h.2
          exact ⟨u, funext fun j => (hu j).symm⟩
        · rw [ite_eq_right h] at hw1; exact False.elim (hw1 rfl)
    unfold pmfR; rw [hpmf, ENNReal.toReal_sum (fun c _ => by
      have hle : (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
          p_d (fun j => G.rep l hl1 hlL c j + 2 * u.val j) *
          p_s c (fun j => G.rep l hl1 hlL c j + 2 * (pairPartner c z u).val j)) ≤ p_out z.val := by
        rw [hpmf]; exact Finset.single_le_sum (f := fun c : Fin (2 ^ (cfg.desc l).a) =>
          ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
            p_d (fun j => G.rep l hl1 hlL c j + 2 * u.val j) *
            p_s c (fun j => G.rep l hl1 hlL c j + 2 * (pairPartner c z u).val j))
          (fun _ _ => by exact bot_le) (Finset.mem_univ c)
      exact ne_top_of_le_ne_top (p_out.apply_ne_top _) hle)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ENNReal.tsum_toReal_eq (fun u => ENNReal.mul_ne_top (p_d.apply_ne_top _) ((p_s c).apply_ne_top _))]
    exact tsum_congr fun u => ENNReal.toReal_mul
  have hqf_eq : ∀ z, ((gaussianRho (G.s (l - 1)) (embM z) / G.Z l) *
      ∑ c : Fin (2 ^ (cfg.desc l).a), (∑' u, gaussianRho (G.s (l - 1)) (embC c u - embM z)) /
        (∑' u, gaussianRho (Real.sqrt 2 * G.s (l - 1)) (embC c u))) = q_fifo z := fun z => by
    dsimp only [q_fifo, embM, embC]; rw [← hsl]
  -- `q_fifo` sums to 1 over `{w // cfg.lvlMem l w}`
  have hq_lm1_sum : Summable (fun z : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
      gaussianRho (G.s (l - 1)) (G.emb z.val) / G.Z (l - 1)) := by
    have h := (G.hZ_sum (l - 1) (by omega)).summable.div_const (G.Z (l - 1))
    exact hlm1_eq ▸ h
  have hq_lm1_one : (∑' z : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
      gaussianRho (G.s (l - 1)) (G.emb z.val) / G.Z (l - 1)) = 1 := by
    have h : (∑' z : {w : Fin cfg.m → ℤ // cfg.lvlMem (l - 1 + 1) w},
        gaussianRho (G.s (l - 1)) (G.emb z.val) / G.Z (l - 1)) = 1 := by
      rw [tsum_div_const, (G.hZ_sum (l - 1) (by omega)).tsum_eq, div_self (G.hZ_pos (l - 1) (by omega)).ne']
    exact hlm1_eq ▸ h
  have hqf_sum : Summable q_fifo :=
    (hq_lm1_sum.mul_left _).of_nonneg_of_le (fun z => mul_nonneg (div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos l hlL).le)
      (Finset.sum_nonneg fun c _ => div_nonneg (tsum_nonneg fun _ => (gaussianRho_pos _ _).le)
        (tsum_nonneg fun _ => (gaussianRho_pos _ _).le)))
      (fun z => by rw [← hqf_eq z]; exact (htwo.1 z).2)
  have hqf_tsum1 : (∑' z, q_fifo z) = 1 := by
    have hE : ENNReal.ofReal (∑' z, q_fifo z) = 1 := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos l hlL).le)
        (Finset.sum_nonneg fun c _ => div_nonneg (tsum_nonneg fun _ => (gaussianRho_pos _ _).le)
          (tsum_nonneg fun _ => (gaussianRho_pos _ _).le))) hqf_sum]
      have htermE : ∀ z, ENNReal.ofReal (q_fifo z) = ∑ c : Fin (2 ^ (cfg.desc l).a), ∑' u,
          ENNReal.ofReal (gaussianRho (G.s l) (embC c u) / G.Z l) *
          ENNReal.ofReal (gaussianRho (G.s l) (embC c (pairPartner c z u)) / (∑' v, gaussianRho (G.s l) (embC c v))) := fun z => by
        have hrew : q_fifo z = ∑ c : Fin (2 ^ (cfg.desc l).a), ∑' u,
            (gaussianRho (G.s l) (embC c u) / G.Z l) *
            (gaussianRho (G.s l) (embC c (pairPartner c z u)) / (∑' v, gaussianRho (G.s l) (embC c v))) := by
          dsimp only [q_fifo]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
          have hpar : ∀ u, (gaussianRho (G.s l) (embC c u) / G.Z l) *
              (gaussianRho (G.s l) (embC c (pairPartner c z u)) / (∑' v, gaussianRho (G.s l) (embC c v))) =
              ((gaussianRho (G.s (l - 1)) (G.emb z.val) / G.Z l) / (∑' v, gaussianRho (G.s l) (embC c v))) *
                gaussianRho (G.s (l - 1)) (embC c u - embM z) := fun u => by
            rw [hsl, div_mul_div_comm, gaussianRho_parallelogram (G.hs_pos (l - 1) (by omega)) _ _ _ (hpair c z u), ← hsl]
            dsimp only [embM]; ring
          rw [tsum_congr hpar, tsum_mul_left]; dsimp only [embC, embM]; ring
        rw [hrew, ENNReal.ofReal_sum_of_nonneg (fun c _ => tsum_nonneg fun _ =>
          mul_nonneg (div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos l hlL).le)
            (div_nonneg (gaussianRho_pos _ _).le (tsum_nonneg fun _ => (gaussianRho_pos _ _).le)))]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hsu : Summable fun u => (gaussianRho (G.s l) (embC c u) / G.Z l) *
            (gaussianRho (G.s l) (embC c (pairPartner c z u)) / (∑' v, gaussianRho (G.s l) (embC c v))) := by
          have hpar : ∀ u, (gaussianRho (G.s l) (embC c u) / G.Z l) *
              (gaussianRho (G.s l) (embC c (pairPartner c z u)) / (∑' v, gaussianRho (G.s l) (embC c v))) =
              ((gaussianRho (G.s (l - 1)) (G.emb z.val) / G.Z l) / (∑' v, gaussianRho (G.s l) (embC c v))) *
                gaussianRho (G.s (l - 1)) (embC c u - embM z) := fun u => by
            rw [hsl, div_mul_div_comm, gaussianRho_parallelogram (G.hs_pos (l - 1) (by omega)) _ _ _ (hpair c z u), ← hsl]
            dsimp only [embM]; ring
          simp_rw [hpar]; exact ((G.hsmooth_num l hl z).1 c).mul_left _
        rw [ENNReal.ofReal_tsum_of_nonneg (fun u => mul_nonneg (div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos l hlL).le)
            (div_nonneg (gaussianRho_pos _ _).le (tsum_nonneg fun _ => (gaussianRho_pos _ _).le))) hsu]
        exact tsum_congr fun u => ENNReal.ofReal_mul (div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos l hlL).le)
      rw [tsum_congr htermE, ennreal_tsum_sum]
      have hswap : ∀ c : Fin (2 ^ (cfg.desc l).a),
          (∑' z, ∑' u, ENNReal.ofReal (gaussianRho (G.s l) (embC c u) / G.Z l) *
            ENNReal.ofReal (gaussianRho (G.s l) (embC c (pairPartner c z u)) / (∑' v, gaussianRho (G.s l) (embC c v)))) =
          ENNReal.ofReal ((∑' u, gaussianRho (G.s l) (embC c u)) / G.Z l) := fun c => by
        rw [tsum_comm]
        have hRc_pos : 0 < ∑' v : {w : Fin cfg.m → ℤ // cfg.lvlMem l w}, gaussianRho (G.s l) (embC c v) :=
          lt_of_lt_of_le (mul_pos (G.hVden_pos l hl) (by linarith only [(G.heden_bds l hl).2]))
            (G.hsmooth_den l hl c).2.1
        have hinner : ∀ u, (∑' z, ENNReal.ofReal (gaussianRho (G.s l) (embC c u) / G.Z l) *
            ENNReal.ofReal (gaussianRho (G.s l) (embC c (pairPartner c z u)) / (∑' v, gaussianRho (G.s l) (embC c v)))) =
            ENNReal.ofReal (gaussianRho (G.s l) (embC c u) / G.Z l) := fun u => by
          rw [ENNReal.tsum_mul_left]
          let e : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} ≃ {w : Fin cfg.m → ℤ // cfg.lvlMem l w} :=
            ⟨fun z => pairPartner c z u,
             fun v => ⟨fun j => v.val j + G.rep l hl1 hlL c j + u.val j, by
               have hv : cfg.lvlMem (l - 1 + 1) v.val := by rw [hlm1_eq]; exact v.property
               have hr : cfg.lvlMem (l - 1 + 1) (G.rep l hl1 hlL c) := by rw [hlm1_eq]; exact hrepM c
               have hu : cfg.lvlMem (l - 1 + 1) u.val := by rw [hlm1_eq]; exact u.property
               have hadd := G.hLvlAdd (l - 1) (by omega) _ u.val (G.hLvlAdd (l - 1) (by omega) v.val _ hv hr) hu
               rwa [hlm1_eq] at hadd⟩,
             fun z => Subtype.ext <| funext fun j => by dsimp only [pairPartner]; ring,
             fun v => Subtype.ext <| funext fun j => by dsimp only [pairPartner]; ring⟩
          have h1 : (∑' z, ENNReal.ofReal (gaussianRho (G.s l) (embC c (pairPartner c z u)) / (∑' v, gaussianRho (G.s l) (embC c v)))) = 1 := by
            have heq_e := Equiv.tsum_eq e (fun v => ENNReal.ofReal (gaussianRho (G.s l) (embC c v) / (∑' v', gaussianRho (G.s l) (embC c v'))))
            dsimp only [e, Equiv.coe_fn_mk] at heq_e
            rw [heq_e,
                ← ENNReal.ofReal_tsum_of_nonneg (fun _ => div_nonneg (gaussianRho_pos _ _).le hRc_pos.le)
                  ((G.hsmooth_den l hl c).1.div_const _),
                tsum_div_const, div_self hRc_pos.ne', ENNReal.ofReal_one]
          rw [h1, mul_one]
        simp_rw [hinner]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos l hlL).le)
            ((G.hsmooth_den l hl c).1.div_const _), tsum_div_const]
      simp_rw [hswap]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => div_nonneg (tsum_nonneg fun _ => (gaussianRho_pos _ _).le) (G.hZ_pos l hlL).le)]
      have htot : (∑ c : Fin (2 ^ (cfg.desc l).a), (∑' u, gaussianRho (G.s l) (embC c u)) / G.Z l) = 1 := by
        rw [← Finset.sum_div, div_eq_one_iff_eq (G.hZ_pos l hlL).ne']
        let e : (Fin (2 ^ (cfg.desc l).a) × {w : Fin cfg.m → ℤ // cfg.lvlMem l w}) ≃
            {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} :=
          Equiv.ofBijective (fun p => ⟨fun j => G.rep l hl1 hlL p.1 j + 2 * p.2.val j,
              (G.hrep_shift l hl1 hlL p.1 p.2).1⟩)
            ⟨fun p1 p2 heq => by
              have hval := congrArg Subtype.val heq
              dsimp only at hval
              have hc : p1.1 = p2.1 := Fin.ext <| by
                rw [← (G.hrep_shift l hl1 hlL p1.1 p1.2).2, ← (G.hrep_shift l hl1 hlL p2.1 p2.2).2, hval]
              cases p1; cases p2; dsimp only at hc; subst hc
              congr 1; apply Subtype.ext; funext j
              have hj := congrFun hval j
              dsimp only at hj; linarith only [hj],
             fun w => by
              have hc_lt := towerCoset_lt G.hValid hl1 hlL w.val
              obtain ⟨u, hu, _⟩ := G.hcos_rep l hl1 hlL ⟨towerCoset cfg l w.val, hc_lt⟩ w.val w.property rfl
              exact ⟨(⟨towerCoset cfg l w.val, hc_lt⟩, u), Subtype.ext <| funext fun j => (hu j).symm⟩⟩
        rw [← (G.hZ_sum l hlL).tsum_eq, ← Equiv.tsum_eq e]
        have hsum_p := Summable.comp_injective
          (f := fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} => gaussianRho (G.s l) (G.emb w.val))
          (G.hZ_sum l hlL).summable e.injective
        have hprod := hsum_p.tsum_prod' (fun c => (G.hsmooth_den l hl c).1)
        dsimp only [Function.comp_def, e, Equiv.ofBijective_apply] at hprod
        rw [hprod, tsum_fintype]
        rfl
      rw [htot, ENNReal.ofReal_one]
    exact ENNReal.ofReal_eq_one.mp hE
  have hqf_ratio : ∀ z, (1 / f_l) * (gaussianRho (G.s (l - 1)) (G.emb z.val) / G.Z (l - 1)) ≤ q_fifo z ∧
      q_fifo z ≤ f_l * (gaussianRho (G.s (l - 1)) (G.emb z.val) / G.Z (l - 1)) := by
    have h1md : 0 < 1 - G.eden l := by linarith only [(G.heden_bds l hl).2]
    have h1mn : 0 < 1 - G.enum l := by linarith only [(G.henum_bds l hl).2]
    have h1pd : 0 < 1 + G.eden l := by linarith only [(G.heden_bds l hl).1]
    have hB_pos : 0 < (G.V_num l * G.Z (l - 1)) / (G.V_den l * G.Z l) :=
      div_pos (mul_pos (G.hVnum_pos l hl) (G.hZ_pos (l - 1) (by omega)))
        (mul_pos (G.hVden_pos l hl) (G.hZ_pos l hlL))
    have hDR : DensityRatioBound q_fifo (fun z => gaussianRho (G.s (l - 1)) (G.emb z.val) / G.Z (l - 1)) f_l := by
      refine ⟨((1 - G.enum l) / (1 + G.eden l)) * ((G.V_num l * G.Z (l - 1)) / (G.V_den l * G.Z l)),
        ((1 + G.enum l) / (1 - G.eden l)) * ((G.V_num l * G.Z (l - 1)) / (G.V_den l * G.Z l)),
        by positivity, ?_, ?_, fun z => by rw [← hqf_eq z]; exact htwo.1 z⟩
      · refine mul_le_mul_of_nonneg_right ?_ hB_pos.le
        rw [div_le_div_iff₀ h1pd h1md]; nlinarith only [(G.henum_bds l hl).1, (G.heden_bds l hl).1]
      · dsimp only [f_l]; exact le_of_eq (by field_simp [h1md.ne', h1mn.ne', h1pd.ne'])
    exact hDR.pointwise_bounds (fun _ => div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos (l - 1) (by omega)).le)
      hqf_sum hq_lm1_sum hqf_tsum1 hq_lm1_one
  refine ⟨hsupp_out, ⟨fun w hw => by rw [hlm1_eq]; exact hsupp_out w hw, ?_⟩, hqf_ratio, ?_⟩
  · obtain ⟨a, b, ha, hab, hKb, hpt⟩ := htwo.2.1
    have hK_eq : K_d * K_s ^ 2 * ((1 + G.enum l) / (1 - G.enum l)) * ((1 + G.eden l) / (1 - G.eden l)) =
        K_d * K_s ^ 2 * f_l := by dsimp only [f_l]; ring
    rw [hK_eq] at hKb
    refine ⟨a, b, ha, hab, hKb, fun z => ?_⟩
    have hz' : cfg.lvlMem l z.val := (congrArg (fun k => cfg.lvlMem k z.val) hlm1_eq).mp z.property
    have h := hpt ⟨z.val, hz'⟩
    dsimp only [embM] at h
    rw [← hdens_out ⟨z.val, hz'⟩] at h
    exact h
  · intro c_lo c_hi hclo hpt z
    have hsand := htwo.2.2 (c_lo := c_lo) (c_hi := c_hi) hclo.le
      (fun c u => by rw [← hsl]; exact hpt ⟨_, (G.hrep_shift l hl1 hlL c u).1⟩) z
    dsimp only at hsand
    rw [← hdens_out z, hqf_eq z] at hsand
    exact hsand

/-- 1-FIFO Level-2 unconditioned distribution bound (`fifo_uncond_core` at `l = 2`).
With Level 3 as a 1-slot combiner, `p_Z` is directly `IsGoodLvlDist 2 (G.K 2)` and
every FIFO-2 slot is `IsGoodCosetDist 2 c (G.K 2)`, giving `alpha = K 2^2 * f2` and `K_span = K 2^3 * f2`! -/
theorem fifo2_uncond_bounds
    {p_Z : PMF (Fin cfg.m → ℤ)} (hpZ : G.IsGoodLvlDist 2 (G.K 2) p_Z)
    (p_s2 : Fin (2 ^ (cfg.desc 2).a) → PMF (Fin cfg.m → ℤ))
    (hps2 : ∀ c, G.IsGoodCosetDist 2 (by decide) (by have := G.hValid.hLf4; omega) c (G.K 2) (p_s2 c)) :
    let p_W : PMF (Fin cfg.m → ℤ) := p_Z.bind fun z =>
      let c := towerCoset cfg 2 z
      if hc : c < 2 ^ (cfg.desc 2).a then (p_s2 ⟨c, hc⟩).map fun zOld j => (z j + zOld j) / 2
      else PMF.pure 0
    (∀ w, p_W w ≠ 0 → cfg.lvlMem 2 w) ∧
    (∀ w : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w},
      pmfR p_W w.val ≤ G.alpha * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1)) ∧
    ∃ a_t b_t : ℝ, 0 < a_t ∧ a_t ≤ 1 ∧ 1 ≤ b_t ∧ 1 / G.alpha ≤ a_t ∧ b_t ≤ G.K_span * a_t ∧
      ∀ w : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w},
        a_t * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1) ≤ pmfR p_W w.val ∧
        pmfR p_W w.val ≤ b_t * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1) := by
  intro p_W
  have hLf4 := G.hValid.hLf4
  have hK2_ge1 : 1 ≤ G.K 2 := G.hK_ge1 2 le_rfl (by omega)
  have hK2_pos : 0 < G.K 2 := lt_of_lt_of_le zero_lt_one hK2_ge1
  have hf2_ge1 : 1 ≤ G.f2 := by
    rw [G.hf2_def]
    have h1 : 1 ≤ (1 + G.enum 2) / (1 - G.enum 2) := (one_le_div (by linarith only [(G.henum_bds 2 rfl).2])).mpr (by linarith only [(G.henum_bds 2 rfl).1])
    have h2 : 1 ≤ (1 + G.eden 2) / (1 - G.eden 2) := (one_le_div (by linarith only [(G.heden_bds 2 rfl).2])).mpr (by linarith only [(G.heden_bds 2 rfl).1])
    nlinarith only [h1, h2]
  have hcore := G.fifo_uncond_core 2 rfl hK2_ge1 hpZ p_s2 hps2
  obtain ⟨a0, b0, ha0, hab0, hKb0, hpt0⟩ := hcore.2.1.2
  have hKspan_eq : G.K 2 * G.K 2 ^ 2 * (((1 + G.enum 2) / (1 - G.enum 2)) * ((1 + G.eden 2) / (1 - G.eden 2))) = G.K_span := by
    rw [G.hKspan_def, G.hf2_def]; ring
  rw [hKspan_eq] at hKb0
  have hq2_sum : Summable (fun z : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w} => gaussianRho (G.s 2) (G.emb z.val) / G.Z 2) :=
    (G.hZ_sum 2 (by omega)).summable.div_const _
  have hq2_one : (∑' z : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w}, gaussianRho (G.s 2) (G.emb z.val) / G.Z 2) = 1 := by
    rw [tsum_div_const, (G.hZ_sum 2 (by omega)).tsum_eq, div_self (G.hZ_pos 2 (by omega)).ne']
  have hpZ_sum : Summable (fun z : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w} => pmfR p_Z z.val) :=
    (pmfR_summable p_Z).subtype _
  have hpZ_one : (∑' z : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w}, pmfR p_Z z.val) = 1 :=
    tsum_pmfR_subtype (cfg.lvlMem 3) p_Z hpZ.1
  have hpZ_pt := hpZ.2.pointwise_bounds (fun _ => div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos 2 (by omega)).le)
    hpZ_sum hq2_sum hpZ_one hq2_one
  have hq1_sum : Summable (fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w} => gaussianRho (G.s 1) (G.emb w.val) / G.Z 1) :=
    (G.hZ_sum 1 (by omega)).summable.div_const _
  have hq1_one : (∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w}, gaussianRho (G.s 1) (G.emb w.val) / G.Z 1) = 1 := by
    rw [tsum_div_const, (G.hZ_sum 1 (by omega)).tsum_eq, div_self (G.hZ_pos 1 (by omega)).ne']
  have hpW_sum : Summable (fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w} => pmfR p_W w.val) :=
    (pmfR_summable p_W).subtype _
  have hpW_one : (∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w}, pmfR p_W w.val) = 1 :=
    tsum_pmfR_subtype (cfg.lvlMem 2) p_W hcore.1
  have ha0_le1 : a0 ≤ 1 := by
    have hsum := (hq1_sum.mul_left a0).tsum_le_tsum (fun w => (hpt0 w).1) hpW_sum
    rw [tsum_mul_left, hq1_one, hpW_one, mul_one] at hsum; exact hsum
  have hb0_ge1 : 1 ≤ b0 := by
    have hsum := hpW_sum.tsum_le_tsum (fun w => (hpt0 w).2) (hq1_sum.mul_left b0)
    rw [tsum_mul_left, hq1_one, hpW_one, mul_one] at hsum; exact hsum
  have hpW_alpha_lo : ∀ w : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w},
      (1 / G.alpha) * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1) ≤ pmfR p_W w.val := fun w => by
    have h1 := (hcore.2.2.2 (1 / G.K 2) (G.K 2) (by positivity) hpZ_pt w).1
    have h2 := (hcore.2.2.1 w).1; rw [← G.hf2_def] at h2
    calc (1 / G.alpha) * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1)
        = (1 / G.K 2 / G.K 2) * ((1 / G.f2) * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1)) := by
            rw [G.halpha_def]; ring
      _ ≤ (1 / G.K 2 / G.K 2) * _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ pmfR p_W w.val := h1
  have hpW_alpha_hi : ∀ w : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w},
      pmfR p_W w.val ≤ G.alpha * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1) := fun w => by
    have h1 := (hcore.2.2.2 (1 / G.K 2) (G.K 2) (by positivity) hpZ_pt w).2
    have h2 := (hcore.2.2.1 w).2; rw [← G.hf2_def] at h2
    calc pmfR p_W w.val ≤ (G.K 2 * G.K 2) * _ := h1
      _ ≤ (G.K 2 * G.K 2) * (G.f2 * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = G.alpha * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1) := by rw [G.halpha_def]; ring
  have halpha_ge1 : 1 ≤ G.alpha := by
    rw [G.halpha_def]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK2_ge1) hf2_ge1
  refine ⟨hcore.1, hpW_alpha_hi, max a0 (1 / G.alpha), b0, lt_of_lt_of_le ha0 (le_max_left _ _),
    max_le ha0_le1 ((div_le_one (lt_of_lt_of_le zero_lt_one halpha_ge1)).mpr halpha_ge1),
    hb0_ge1, le_max_right _ _,
    hKb0.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by rw [G.hKspan_def]; positivity)),
    fun w => ⟨?_, (hpt0 w).2⟩⟩
  by_cases hle : a0 ≤ 1 / G.alpha
  · rw [max_eq_right hle]; exact hpW_alpha_lo w
  · rw [max_eq_left (le_of_not_ge hle)]; exact (hpt0 w).1


end GoodTowerData
end Submission.Tower
