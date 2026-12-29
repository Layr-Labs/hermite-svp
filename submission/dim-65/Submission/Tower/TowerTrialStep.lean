import Submission.Tower.TowerTrialSkel

/-!
# 1-FIFO Level-2 Supply & Demand Evaluation Lemmas (`TowerTrialStep`)

Lifts `idealSample3_full_eval` (from `TowerTrialSkel`) directly through the sole FIFO at Level 2:
- Section 1: Helpers (`ennreal_tsum_sum`, `tsum_condCoset_eq`, `sum_coset_pmfR_eq_one`,
  `coset_real_*`, `sum_push_avg`, `supply_g_step`, `babaiUnit` alignment).
- Section 2: `push2_eval`, `pop2_eval`, `pop2_eval_eq`, `supply2_push_valid`, `pop2_valid`,
  `idealSupply2_full_eval`, `idealSupply2_eval_os1`, `idealSample2_bind_eq`, `recomb_c2`,
  `comb_lvlMem`, `idealCoset1_summable`, `idealCoset1_tsum_pos`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`, zero bare `linarith`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators ENNReal
open Submission.Klein Submission.Math.GaussianPoisson Submission.Math.TowerDistortion

namespace GoodTowerData

variable {cfg : TowerConfig} {sb : Nat} {isShort : (Fin cfg.m → Int) → Bool}
variable (G : GoodTowerData cfg sb isShort)

-- =====================================================================
-- Section 1: Helpers, Distortion Bounds & `babaiUnit` Alignment
-- =====================================================================

theorem ennreal_tsum_sum {α β : Type*} [DecidableEq α] (s : Finset α) (f : α → β → ℝ≥0∞) :
    (∑' b, ∑ a ∈ s, f a b) = ∑ a ∈ s, ∑' b, f a b := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tsum_zero]
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [tsum_add, ih]

theorem tsum_condCoset_eq (cfg : TowerConfig) (lvl c : ℕ)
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

theorem tsum_subtype_eq_of_zero_outside {α : Type} {M : Type*}
    [AddCommMonoid M] [TopologicalSpace M] (P : α → Prop) (f : α → M)
    (hsupp : ∀ x, f x ≠ 0 → P x) :
    (∑' x : {x : α // P x}, f x.val) = ∑' x, f x := by
  change (∑' x : ({x : α | P x} : Set α), f x.val) = ∑' x, f x
  exact tsum_subtype_eq_of_support_subset (s := {x : α | P x}) (f := f) fun x hx => hsupp x hx

theorem tsum_pmfR_subtype {α : Type} (P : α → Prop) (p : PMF α)
    (hsupp : ∀ w, p w ≠ 0 → P w) :
    (∑' w : {w : α // P w}, pmfR p w.val) = 1 := by
  rw [tsum_subtype_eq_of_zero_outside P (pmfR p)
    (fun w hw => hsupp w fun h0 => hw (by unfold pmfR; rw [h0, ENNReal.toReal_zero]))]
  exact pmfR_tsum_eq_one p

theorem sum_coset_pmfR_eq_one (hValid : cfg.Valid sb) {l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f)
    (p : PMF (Fin cfg.m → ℤ)) :
    (∑ c : Fin (2 ^ (cfg.desc l).a),
      ENNReal.ofReal (∑' w, if towerCoset cfg l w = c.val then pmfR p w else 0)) = 1 := by
  have hz : ∀ c : Fin (2 ^ (cfg.desc l).a),
      ENNReal.ofReal (∑' w, if towerCoset cfg l w = c.val then pmfR p w else 0) =
      ∑' w, if towerCoset cfg l w = c.val then p w else 0 := fun c => by
    have hs : Summable (fun w => if towerCoset cfg l w = c.val then pmfR p w else 0) :=
      (pmfR_summable p).of_nonneg_of_le (fun w => by split_ifs <;> [exact pmfR_nonneg p w; exact le_rfl])
        (fun w => by split_ifs <;> [exact le_rfl; exact pmfR_nonneg p w])
    rw [ENNReal.ofReal_tsum_of_nonneg (fun w => by split_ifs <;> [exact pmfR_nonneg p w; exact le_rfl]) hs]
    exact tsum_congr fun w => by split_ifs <;> [exact pmfR_ofReal p w; exact ENNReal.ofReal_zero]
  simp_rw [hz]; rw [← ennreal_tsum_sum]
  calc (∑' w, ∑ c : Fin (2 ^ (cfg.desc l).a), if towerCoset cfg l w = c.val then p w else 0)
      = ∑' w, p w := tsum_congr fun w => by
          have hc_lt := towerCoset_lt hValid hl1 hlL w
          rw [Finset.sum_eq_single ⟨towerCoset cfg l w, hc_lt⟩
            (fun c _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm))])
            (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    _ = 1 := p.tsum_coe

theorem coset_real_nn {l : ℕ} (p : PMF (Fin cfg.m → ℤ)) (c : Fin (2 ^ (cfg.desc l).a)) :
    0 ≤ ∑' w, if towerCoset cfg l w = c.val then pmfR p w else 0 :=
  tsum_nonneg fun w => by split_ifs <;> [exact pmfR_nonneg p w; exact le_rfl]

theorem sum_coset_real_eq_one (hValid : cfg.Valid sb) {l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f)
    (p : PMF (Fin cfg.m → ℤ)) :
    (∑ c : Fin (2 ^ (cfg.desc l).a), ∑' w, if towerCoset cfg l w = c.val then pmfR p w else 0) = 1 := by
  have h1 := sum_coset_pmfR_eq_one hValid hl1 hlL p
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => coset_real_nn p c] at h1
  exact ENNReal.ofReal_eq_one.mp h1

theorem coset_real_le_one (hValid : cfg.Valid sb) {l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f)
    (p : PMF (Fin cfg.m → ℤ)) (c : Fin (2 ^ (cfg.desc l).a)) :
    (∑' w, if towerCoset cfg l w = c.val then pmfR p w else 0) ≤ 1 := by
  have h := Finset.single_le_sum (f := fun c' : Fin (2 ^ (cfg.desc l).a) =>
      ∑' w, if towerCoset cfg l w = c'.val then pmfR p w else 0)
    (fun c' _ => coset_real_nn p c') (Finset.mem_univ c)
  rwa [sum_coset_real_eq_one hValid hl1 hlL p] at h

theorem idealCoset_le_one (l : ℕ) (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f)
    (c : Fin (2 ^ (cfg.desc l).a)) :
    (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
      gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j))) / G.Z l ≤ 1 := by
  rw [div_le_one (G.hZ_pos l hlL)]
  let f : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} :=
    fun u => ⟨fun j => G.rep l hl1 hlL c j + 2 * u.val j, (G.hrep_shift l hl1 hlL c u).1⟩
  have hinj : Function.Injective f := fun u1 u2 heq => Subtype.ext <| funext fun j => by
    have hj := congrFun (congrArg Subtype.val heq) j; dsimp only [f] at hj; omega
  have hs := (G.hZ_sum l hlL).summable
  rw [← (G.hZ_sum l hlL).tsum_eq]
  exact (hs.comp_injective hinj).tsum_le_tsum_of_inj f hinj
    (fun _ _ => (gaussianRho_pos _ _).le) (fun _ => le_rfl) hs

theorem sum_push_avg {A C : ℕ} (lens : Fin A → ℕ) (f : Fin A → ℕ → ℝ) (p : Fin A → ℝ)
    (hp1 : ∑ c, p c = 1) :
    (∑ c : Fin A, p c * ∑ c' : Fin A, f c' (if c' = c then min C (lens c + 1) else lens c')) =
      ∑ c : Fin A, ((1 - p c) * f c (lens c) + p c * f c (min C (lens c + 1))) := by
  have h1 : ∀ c : Fin A,
      p c * ∑ c' : Fin A, f c' (if c' = c then min C (lens c + 1) else lens c') =
      ∑ c' : Fin A, p c * f c' (if c' = c then min C (lens c + 1) else lens c') :=
    fun c => Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => ?_
  have hsp := Finset.add_sum_erase Finset.univ
    (fun c => p c * f c' (if c' = c then min C (lens c + 1) else lens c')) (Finset.mem_univ c')
  have hsp_p := Finset.add_sum_erase Finset.univ p (Finset.mem_univ c')
  have her_p : ∑ c ∈ Finset.univ.erase c', p c = 1 - p c' := by linarith only [hsp_p, hp1]
  have her : ∑ c ∈ Finset.univ.erase c', p c * f c' (if c' = c then min C (lens c + 1) else lens c') =
      (1 - p c') * f c' (lens c') := by
    rw [Finset.sum_congr rfl fun c hc => by rw [ite_eq_right (Ne.symm (Finset.mem_erase.mp hc).1)],
        ← Finset.sum_mul, her_p]
  rw [← hsp, ite_eq_left rfl, her, add_comm]

theorem supply_g_step {C : ℕ} {lam p_min p_s : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hpm0 : 0 ≤ p_min) (hp : p_min ≤ p_s) {r : ℕ} (hr : r ≤ C) :
    (1 - p_s) * (lam ^ r - lam ^ C) + p_s * (lam ^ min C (r + 1) - lam ^ C) ≤
      (1 - (1 - lam) * p_min) * (lam ^ r - lam ^ C) := by
  by_cases hlt : r < C
  · rw [Nat.min_eq_right (by omega : r + 1 ≤ C), pow_succ]
    have hdiff : ((1 - (1 - lam) * p_min) * (lam ^ r - lam ^ C)) -
        ((1 - p_s) * (lam ^ r - lam ^ C) + p_s * (lam ^ r * lam - lam ^ C)) =
        (1 - lam) * ((p_s - p_min) * lam ^ r + p_min * lam ^ C) := by ring
    have hnn : 0 ≤ (1 - lam) * ((p_s - p_min) * lam ^ r + p_min * lam ^ C) :=
      mul_nonneg (sub_nonneg.mpr hlam1.le)
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hp) (pow_nonneg hlam0.le r))
          (mul_nonneg hpm0 (pow_nonneg hlam0.le C)))
    linarith only [hdiff, hnn]
  · have heq : r = C := by omega
    subst heq; rw [Nat.min_eq_left (by omega : r ≤ r + 1), sub_self]; linarith only

theorem K2_ge1 : 1 ≤ G.K 2 := G.hK_ge1 2 le_rfl (by have := G.hValid.hLf4; omega)
theorem K2_pos : 0 < G.K 2 := lt_of_lt_of_le zero_lt_one G.K2_ge1

theorem f2_ge1 : 1 ≤ G.f2 := by
  rw [G.hf2_def]
  have h1 := G.henum_bds 2 rfl; have h2 := G.heden_bds 2 rfl
  exact one_le_mul_of_one_le_of_one_le
    ((one_le_div (by linarith only [h1.2])).mpr (by linarith only [h1.1]))
    ((one_le_div (by linarith only [h2.2])).mpr (by linarith only [h2.1]))

theorem alpha_ge1 : 1 ≤ G.alpha := by
  rw [G.halpha_def]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ G.K2_ge1) G.f2_ge1

theorem Kspan_ge1 : 1 ≤ G.K_span := by
  rw [G.hKspan_def]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ G.K2_ge1) G.f2_ge1

noncomputable def lam2 : ℝ := G.K 2 ^ 2 / 2

theorem lam2_bds : 0 < G.lam2 ∧ G.lam2 < 1 := by
  unfold lam2; have hpos : 0 < G.K 2 ^ 2 := by have := G.K2_pos; positivity
  have hlt := G.hR2_lt2; constructor <;> linarith only [hpos, hlt]

theorem KStore_hi {l : ℕ} (hl : 2 ≤ l) : G.KStore l = G.K l := by
  unfold KStore; rw [ite_eq_left hl]
theorem KStore_1 : G.KStore 1 = G.alpha := by
  unfold KStore; rw [ite_eq_right (by decide : ¬(2 ≤ 1))]

theorem KStore_nn {l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) : 0 ≤ G.KStore l := by
  by_cases h2 : 2 ≤ l
  · rw [G.KStore_hi h2]; linarith only [G.hK_ge1 l h2 hlL]
  · have h1 : l = 1 := by omega
    subst h1; rw [G.KStore_1]; linarith only [G.alpha_ge1]

private theorem babaiUnit_go_nn : ∀ k : ℕ, k ≤ cfg.L_f → 0 ≤ babaiUnit.go G k := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk; unfold babaiUnit.go; dsimp only
    have hl1 : 1 ≤ cfg.L_f - k := by omega
    have hlL : cfg.L_f - k ≤ cfg.L_f := by omega
    have hK := G.KStore_nn hl1 hlL
    have ht := G.hbabai_nn _ hl1 hlL
    have hs := ih (by omega)
    split_ifs <;> positivity

theorem babaiUnit_nn {l : ℕ} (hl1 : 1 ≤ l) : 0 ≤ G.babaiUnit l := by
  unfold babaiUnit; split_ifs with htop
  · exact le_rfl
  · exact G.babaiUnit_go_nn (cfg.L_f + 1 - l) (by omega)

theorem hiBadUnit_eq_babaiUnit {l : ℕ} (hl3 : 3 ≤ l) (hlTop : l ≤ cfg.L_f + 1) :
    G.hiBadUnit l = ENNReal.ofReal (G.babaiUnit l) := by
  have haux : ∀ k : ℕ, k ≤ cfg.L_f + 1 - 3 → G.hiBadUnitAux k = ENNReal.ofReal (babaiUnit.go G k) := by
    intro k; induction k with
    | zero => intro _; unfold hiBadUnitAux babaiUnit.go; exact ENNReal.ofReal_zero.symm
    | succ k ih =>
      intro hk
      have hl3' : 3 ≤ cfg.L_f - k := by omega
      have hlL' : cfg.L_f - k ≤ cfg.L_f := by omega
      unfold hiBadUnitAux babaiUnit.go; dsimp only
      rw [ite_eq_left hl3', G.KStore_hi (by omega), ih (by omega)]
      have hK_nn : 0 ≤ G.K (cfg.L_f - k) := by linarith only [G.hK_ge1 _ (by omega) hlL']
      have ht_nn : 0 ≤ G.babaiTail (cfg.L_f - k) := G.hbabai_nn _ (by omega) hlL'
      have hg_nn : 0 ≤ babaiUnit.go G k := G.babaiUnit_go_nn k (by omega)
      rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  unfold hiBadUnit babaiUnit
  by_cases htop : cfg.L_f < l
  · rw [ite_eq_left htop, show cfg.L_f + 1 - l = 0 by omega]; unfold hiBadUnitAux; exact ENNReal.ofReal_zero.symm
  · rw [ite_eq_right htop]; exact haux (cfg.L_f + 1 - l) (by omega)

theorem hiBadRem_empty_3 :
    G.hiBadRem G.fullSkelEmpty.hi 3 =
      ENNReal.ofReal (∑ j ∈ Finset.Icc 3 cfg.L_f,
        ((2 ^ (cfg.desc j).a : ℕ) : ℝ) * (G.babaiUnit (j + 1) + G.KStore j * G.babaiTail j)) := by
  have hLf4 := G.hValid.hLf4
  unfold hiBadRem
  rw [ENNReal.ofReal_sum_of_nonneg (fun j hj => by
    have ⟨hj3, hjL⟩ := Finset.mem_Icc.mp hj
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (G.babaiUnit_nn (by omega)) (mul_nonneg (G.KStore_nn (by omega) hjL) (G.hbabai_nn j (by omega) hjL))))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have ⟨hj3, hjL⟩ := Finset.mem_Icc.mp hj
  have hemp : hiEmptySlots G.fullSkelEmpty.hi j = 2 ^ (cfg.desc j).a := by
    unfold hiEmptySlots fullSkelEmpty; simp only [hj3, hjL, and_self, ↓reduceDIte, Finset.filter_true, Finset.card_fin]
  rw [hemp, hiSlotCost, G.hiBadUnit_eq_babaiUnit (l := j + 1) (by omega) (by omega), G.KStore_hi (by omega)]
  have hK_nn : 0 ≤ G.K j := by linarith only [G.hK_ge1 j (by omega) hjL]
  rw [← ENNReal.ofReal_add (G.babaiUnit_nn (by omega)) (mul_nonneg hK_nn (G.hbabai_nn j (by omega) hjL)),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

theorem babaiUnit_low (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l ≤ 2) :
    G.babaiUnit l = 3 * G.babaiUnit (l + 1) + 2 * G.KStore l * G.babaiTail l := by
  have hLf4 := G.hValid.hLf4
  unfold babaiUnit
  rw [ite_eq_right (by omega : ¬cfg.L_f < l), ite_eq_right (by omega : ¬cfg.L_f < l + 1)]
  have hk : cfg.L_f + 1 - l = (cfg.L_f + 1 - (l + 1)) + 1 := by omega
  have hl : cfg.L_f - (cfg.L_f + 1 - (l + 1)) = l := by omega
  rw [hk]; conv_lhs => unfold babaiUnit.go
  dsimp only; rw [hl, ite_eq_right (by omega : ¬(3 ≤ l))]

-- =====================================================================
-- Section 2: Level-2 FIFO Push / Pop / Supply Evaluators & Helpers
-- =====================================================================

private theorem towerArena_ext {m : ℕ} {a b : TowerArenaState m}
    (h1 : ∀ l c, a.oneSlot l c = b.oneSlot l c)
    (h2 : ∀ l c, a.fifo l c = b.fifo l c) : a = b := by
  cases a; cases b; congr 1 <;> funext l c
  · exact h1 l c
  · exact h2 l c

theorem push2_eval (S : FullSkel cfg) (c : Fin (2 ^ (cfg.desc 2).a))
    (pc : PMF (Fin cfg.m → ℤ)) (g : TowerArenaState cfg.m → ℝ≥0∞) :
    (∑' w, pc w * ∑' ar, fullArenaPMF S ar *
      (if (ar.fifo 2 c.val).length < cfg.fifoCap then
        g (ar.setFifo 2 c.val (ar.fifo 2 c.val ++ [w])) else g ar)) =
    let S' : FullSkel cfg :=
      if (S.qs2 c).length < cfg.fifoCap then ⟨S.hi, Function.update S.qs2 c (S.qs2 c ++ [pc]), S.os1⟩ else S
    ∑' ar', fullArenaPMF S' ar' * g ar' := by
  dsimp only; classical
  by_cases hlt : (S.qs2 c).length < cfg.fifoCap
  · rw [ite_eq_left hlt, ← fullArenaPMF_push2 S c pc]
    trans (∑' ar, fullArenaPMF S ar * ∑' w, pc w * g (ar.setFifo 2 c.val (ar.fifo 2 c.val ++ [w])))
    · rw [tsum_congr fun w => ENNReal.tsum_mul_left.symm, tsum_comm]
      refine tsum_congr fun ar => ?_
      by_cases har : fullArenaPMF S ar = 0
      · simp only [har, zero_mul, mul_zero, tsum_zero]
      · rw [(fullArenaPMF_low_props S ar har).1 c]; simp only [hlt, ↓reduceIte, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun w => by ring
    · symm
      trans (∑' ar', ∑' ar, fullArenaPMF S ar *
          ((∑' w, if ar' = ar.setFifo 2 c.val (ar.fifo 2 c.val ++ [w]) then pc w else 0) * g ar'))
      · exact tsum_congr fun ar' => by
          rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun ar => by rw [PMF.map_apply, mul_assoc]
      rw [tsum_comm]; refine tsum_congr fun ar => ?_
      trans (∑' ar', ∑' w, fullArenaPMF S ar *
          ((if ar' = ar.setFifo 2 c.val (ar.fifo 2 c.val ++ [w]) then pc w else 0) * g ar'))
      · exact tsum_congr fun ar' => by rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      rw [tsum_comm, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun w => by
        rw [tsum_eq_single (ar.setFifo 2 c.val (ar.fifo 2 c.val ++ [w]))
          (fun a ha => by rw [ite_eq_right ha, zero_mul, mul_zero]), ite_eq_left rfl]
  · rw [ite_eq_right hlt]
    trans (∑' w, pc w * ∑' ar, fullArenaPMF S ar * g ar)
    · refine tsum_congr fun w => congrArg (pc w * ·) (tsum_congr fun ar => ?_)
      by_cases har : fullArenaPMF S ar = 0
      · simp only [har, zero_mul]
      · rw [(fullArenaPMF_low_props S ar har).1 c, ite_eq_right hlt]
    · rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem pop2_eval (S : FullSkel cfg) (c : Fin (2 ^ (cfg.desc 2).a))
    (g : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞) :
    let p_s : PMF (Fin cfg.m → ℤ) := match S.qs2 c with
      | p :: _ => p | [] => G.idealCosetPMF 2 (by decide) (by have := G.hValid.hLf4; omega) c
    let S' : FullSkel cfg := ⟨S.hi, Function.update S.qs2 c (S.qs2 c).tail, S.os1⟩
    (∑' ar, fullArenaPMF S ar * match ar.fifo 2 c.val with
      | wOld :: rest => g wOld (ar.setFifo 2 c.val rest)
      | [] => ∑' wOld, p_s wOld * g wOld ar) =
    ∑' wOld, p_s wOld * ∑' ar', fullArenaPMF S' ar' * g wOld ar' := by
  intro p_s S'; classical
  cases hq : S.qs2 c with
  | nil =>
    have hS' : S' = S := by
      cases S with | mk hi qs2 os1 =>
        dsimp only [S']; dsimp only at hq; congr 1; funext x
        by_cases hxc : x = c
        · subst hxc; rw [Function.update_self, hq]; rfl
        · rw [Function.update_of_ne hxc]
    rw [hS']
    trans (∑' ar, fullArenaPMF S ar * ∑' wOld, p_s wOld * g wOld ar)
    · refine tsum_congr fun ar => ?_
      by_cases har : fullArenaPMF S ar = 0
      · simp only [har, zero_mul]
      · have hlen := (fullArenaPMF_low_props S ar har).1 c
        rw [hq, List.length_nil] at hlen
        rw [List.eq_nil_of_length_eq_zero hlen]
    · rw [tsum_congr fun ar => ENNReal.tsum_mul_left.symm, tsum_comm]
      exact tsum_congr fun wOld => by
        rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun ar => by ring
  | cons p rest =>
    have hps : p_s = p := by dsimp only [p_s]; rw [hq]
    have hSt : S' = ⟨S.hi, Function.update S.qs2 c rest, S.os1⟩ := by
      dsimp only [S']; rw [hq]; rfl
    rw [hps, hSt, fullArenaPMF_pop2 S c p rest hq]
    trans (∑' ar, ∑' ar', fullArenaPMF S' ar' *
        ((∑' wOld, if ar = ar'.setFifo 2 c.val (wOld :: ar'.fifo 2 c.val) then p wOld else 0) *
          match ar.fifo 2 c.val with | wOld :: r => g wOld (ar.setFifo 2 c.val r) | [] => ∑' wOld, p wOld * g wOld ar))
    · exact tsum_congr fun ar => by
        rw [hSt, PMF.bind_apply, ← ENNReal.tsum_mul_right]
        exact tsum_congr fun ar' => by rw [PMF.map_apply, mul_assoc]
    rw [tsum_comm]
    trans (∑' ar', ∑' wOld, p wOld * (fullArenaPMF S' ar' * g wOld ar'))
    · refine tsum_congr fun ar' => ?_
      trans (∑' ar, ∑' wOld, fullArenaPMF S' ar' *
          ((if ar = ar'.setFifo 2 c.val (wOld :: ar'.fifo 2 c.val) then p wOld else 0) *
            match ar.fifo 2 c.val with | wOld :: r => g wOld (ar.setFifo 2 c.val r) | [] => ∑' wOld, p wOld * g wOld ar))
      · exact tsum_congr fun ar => by rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]; refine tsum_congr fun wOld => ?_
      rw [tsum_eq_single (ar'.setFifo 2 c.val (wOld :: ar'.fifo 2 c.val))
        (fun a ha => by rw [ite_eq_right ha, zero_mul, mul_zero]), ite_eq_left rfl]
      have hget : (ar'.setFifo 2 c.val (wOld :: ar'.fifo 2 c.val)).fifo 2 c.val = wOld :: ar'.fifo 2 c.val := by
        unfold TowerArenaState.setFifo; dsimp only; rw [ite_eq_left ⟨rfl, rfl⟩]
      have hclr : (ar'.setFifo 2 c.val (wOld :: ar'.fifo 2 c.val)).setFifo 2 c.val (ar'.fifo 2 c.val) = ar' :=
        towerArena_ext (fun _ _ => rfl) fun l x => by
          unfold TowerArenaState.setFifo; dsimp only
          by_cases h : l = 2 ∧ x = c.val
          · rw [ite_eq_left h, h.1, h.2]
          · simp only [h, ↓reduceIte]
      rw [hget]; dsimp only; rw [hclr]; ring
    · rw [tsum_comm, hSt]; exact tsum_congr fun wOld => ENNReal.tsum_mul_left

theorem pop2_eval_eq (S : FullSkel cfg) (c : Fin (2 ^ (cfg.desc 2).a))
    (g : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞) :
    let p_s : PMF (Fin cfg.m → ℤ) := match S.qs2 c with
      | p :: _ => p | [] => G.idealCosetPMF 2 (by decide) (by have := G.hValid.hLf4; omega) c
    let S' : FullSkel cfg := ⟨S.hi, Function.update S.qs2 c (S.qs2 c).tail, S.os1⟩
    (∑' ar, fullArenaPMF S ar *
      match ar.fifo 2 c.val with
      | wOld :: rest => g wOld (ar.setFifo 2 c.val rest)
      | [] => ∑' wOld, G.idealCosetPMF 2 (by decide) (by have := G.hValid.hLf4; omega) c wOld * g wOld ar) =
    ∑' wOld, p_s wOld * ∑' ar', fullArenaPMF S' ar' * g wOld ar' := by
  have hLf4 := G.hValid.hLf4
  intro p_s S'
  have hstep : (∑' ar, fullArenaPMF S ar *
        match ar.fifo 2 c.val with
        | wOld :: rest => g wOld (ar.setFifo 2 c.val rest)
        | [] => ∑' wOld, G.idealCosetPMF 2 (by decide) (by omega) c wOld * g wOld ar) =
      ∑' ar, fullArenaPMF S ar *
        match ar.fifo 2 c.val with
        | wOld :: rest => g wOld (ar.setFifo 2 c.val rest)
        | [] => ∑' wOld, p_s wOld * g wOld ar := by
    refine tsum_congr fun ar => ?_
    by_cases har : fullArenaPMF S ar = 0; · simp only [har, zero_mul]
    have hlen := (fullArenaPMF_low_props S ar har).1 c
    cases hfi : ar.fifo 2 c.val with
    | cons _ _ => rfl
    | nil =>
      rw [hfi, List.length_nil] at hlen
      have hq_nil : S.qs2 c = [] := List.eq_nil_of_length_eq_zero hlen.symm
      dsimp only [p_s]; rw [hq_nil]
  rw [hstep]
  exact G.pop2_eval S c g

theorem supply2_push_valid (S : FullSkel cfg) (hS : G.fullSkelValid S) (S_hi' : HiSkel cfg)
    (hShi : G.hiSkelValid S_hi') (p_z : PMF (Fin cfg.m → ℤ)) (hp_z : G.IsGoodLvlDist 2 (G.K 2) p_z)
    (c : Fin (2 ^ (cfg.desc 2).a)) :
    let Zp := ∑' z, if towerCoset cfg 2 z = c.val then pmfR p_z z else 0
    let pc := if h : 0 < Zp then condCosetPMF cfg 2 c.val p_z h
              else G.idealCosetPMF 2 (by decide) (by have := G.hValid.hLf4; omega) c
    let S' : FullSkel cfg :=
      if (S.qs2 c).length < cfg.fifoCap then ⟨S_hi', Function.update S.qs2 c (S.qs2 c ++ [pc]), S.os1⟩
      else ⟨S_hi', S.qs2, S.os1⟩
    G.fullSkelValid S' := by
  have hLf4 := G.hValid.hLf4
  dsimp only
  have hpc_good : G.IsGoodCosetDist 2 (by decide) (by omega) c (G.K 2)
      (if h : 0 < ∑' z, if towerCoset cfg 2 z = c.val then pmfR p_z z else 0 then
        condCosetPMF cfg 2 c.val p_z h else G.idealCosetPMF 2 (by decide) (by omega) c) := by
    obtain ⟨hpos, hg⟩ := G.condCoset_isGood (by decide) (by omega) hp_z c
    rw [dite_eq_left hpos]; exact hg
  by_cases hlt : (S.qs2 c).length < cfg.fifoCap
  · rw [ite_eq_left hlt]
    refine ⟨hShi, fun c' => ?_, hS.2.2⟩
    by_cases hc : c' = c
    · subst hc; dsimp only; rw [Function.update_self, List.length_append, List.length_singleton]
      refine ⟨by omega, fun p hp => ?_⟩
      rcases List.mem_append.mp hp with h1 | h2
      · exact (hS.2.1 c').2 p h1
      · rw [List.mem_singleton.mp h2]; exact hpc_good
    · dsimp only; rw [Function.update_of_ne hc]; exact hS.2.1 c'
  · rw [ite_eq_right hlt]; exact ⟨hShi, hS.2.1, hS.2.2⟩

theorem pop2_valid (S : FullSkel cfg) (hS : G.fullSkelValid S) (S_hi' : HiSkel cfg)
    (hShi : G.hiSkelValid S_hi') (c : Fin (2 ^ (cfg.desc 2).a)) :
    G.fullSkelValid ⟨S_hi', Function.update S.qs2 c (S.qs2 c).tail, S.os1⟩ := by
  refine ⟨hShi, fun c' => ?_, hS.2.2⟩
  by_cases hc : c' = c
  · subst hc; dsimp only; rw [Function.update_self]
    cases hq : S.qs2 c' with
    | nil => exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
    | cons p rest =>
      have hlen := (hS.2.1 c').1; rw [hq, List.length_cons] at hlen
      rw [List.tail_cons]
      exact ⟨by omega, fun q hq' => (hS.2.1 c').2 q (by rw [hq]; exact List.mem_cons_of_mem p hq')⟩
  · dsimp only; rw [Function.update_of_ne hc]; exact hS.2.1 c'

/-- Universal 1-FIFO Level-2 `idealSupplyOne 2` evaluation on `fullArenaPMF S`. -/
theorem idealSupply2_full_eval (cBad : ℝ≥0∞) (S : FullSkel cfg) (hS : G.fullSkelValid S)
    (Φ : TowerArenaState cfg.m → ℝ≥0∞) (B : ℝ≥0∞)
    (hB : ∀ (S_hi' : HiSkel cfg), G.hiSkelValid S_hi' →
      ∀ (p_z : PMF (Fin cfg.m → ℤ)), G.IsGoodLvlDist 2 (G.K 2) p_z →
        (∑ c : Fin (2 ^ (cfg.desc 2).a),
          ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c.val then pmfR p_z z else 0) *
            let Zp := ∑' z, if towerCoset cfg 2 z = c.val then pmfR p_z z else 0
            let pc := if h : 0 < Zp then condCosetPMF cfg 2 c.val p_z h
                      else G.idealCosetPMF 2 (by decide) (by have := G.hValid.hLf4; omega) c
            let S' : FullSkel cfg :=
              if (S.qs2 c).length < cfg.fifoCap then
                ⟨S_hi', Function.update S.qs2 c (S.qs2 c ++ [pc]), S.os1⟩
              else ⟨S_hi', S.qs2, S.os1⟩
            ∑' ar', fullArenaPMF S' ar' * Φ ar') ≤
          B + cBad * G.hiBadRem S_hi' 3) :
    (∑' ar, fullArenaPMF S ar * ∑' r, G.idealSupplyOne 2 ar r * (cBad * (r.badStore : ℝ≥0∞) + Φ r.ar)) ≤
      B + cBad * (G.hiBadUnit 3 + G.hiBadRem S.hi 3 + ENNReal.ofReal (G.K 2 * G.babaiTail 2)) := by
  have hLf4 := G.hValid.hLf4
  let ψ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun z ar1 =>
    let c := towerCoset cfg 2 z
    if (ar1.fifo 2 c).length < cfg.fifoCap then
      cBad * (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1) + Φ (ar1.setFifo 2 c (ar1.fifo 2 c ++ [z]))
    else Φ ar1
  have hrew : ∀ ar, (∑' r, G.idealSupplyOne 2 ar r * (cBad * (r.badStore : ℝ≥0∞) + Φ r.ar)) =
      ∑' r1, G.idealSample 3 ar r1 * (cBad * (r1.badStore : ℝ≥0∞) + ψ r1.w r1.ar) := fun ar => by
    unfold idealSupplyOne; classical
    trans (∑' r, ∑' r1, G.idealSample 3 ar r1 *
        ((if r = (if (r1.ar.fifo 2 (towerCoset cfg 2 r1.w)).length < cfg.fifoCap then
            ⟨r1.w, r1.ar.setFifo 2 (towerCoset cfg 2 r1.w) (r1.ar.fifo 2 (towerCoset cfg 2 r1.w) ++ [r1.w]),
             r1.uf2, r1.badStore + (if towerStoreCheck cfg 2 r1.w then 0 else 1), r1.nCalls⟩
          else r1) then (1 : ℝ≥0∞) else 0) * (cBad * (r.badStore : ℝ≥0∞) + Φ r.ar)))
    · exact tsum_congr fun r => by
        rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun r1 => ?_
        dsimp only
        by_cases h : r = (if (r1.ar.fifo 2 (towerCoset cfg 2 r1.w)).length < cfg.fifoCap then
            ⟨r1.w, r1.ar.setFifo 2 (towerCoset cfg 2 r1.w) (r1.ar.fifo 2 (towerCoset cfg 2 r1.w) ++ [r1.w]),
             r1.uf2, r1.badStore + (if towerStoreCheck cfg 2 r1.w then 0 else 1), r1.nCalls⟩
          else r1)
        · rw [ite_eq_left h, ite_eq_left h, one_mul]
        · rw [ite_eq_right h, ite_eq_right h, zero_mul, mul_zero]
    rw [tsum_comm]; refine tsum_congr fun r1 => ?_
    rw [tsum_eq_single _ (fun r hr => by rw [ite_eq_right hr, zero_mul, mul_zero]), ite_eq_left rfl, one_mul]
    dsimp only [ψ]; by_cases hlt : (r1.ar.fifo 2 (towerCoset cfg 2 r1.w)).length < cfg.fifoCap
    · rw [ite_eq_left hlt, ite_eq_left hlt]; dsimp only
      refine congrArg (G.idealSample 3 ar r1 * ·) ?_
      rw [Nat.cast_add, mul_add, add_assoc]
      refine congrArg (cBad * (r1.badStore : ℝ≥0∞) + ·) (congrArg (· + _) ?_)
      by_cases hst : towerStoreCheck cfg 2 r1.w = true
      · simp only [hst, ↓reduceIte, Nat.cast_zero]
      · simp only [hst, Bool.false_eq_true, ↓reduceIte, Nat.cast_one]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hrew ar)]
  have hB' : B + cBad * ENNReal.ofReal (G.K 2 * G.babaiTail 2) + cBad * (G.hiBadUnit 3 + G.hiBadRem S.hi 3) =
      B + cBad * (G.hiBadUnit 3 + G.hiBadRem S.hi 3 + ENNReal.ofReal (G.K 2 * G.babaiTail 2)) := by ring
  rw [← hB']
  refine G.idealSample3_full_eval cBad S hS ψ (B + cBad * ENNReal.ofReal (G.K 2 * G.babaiTail 2)) ?_
  intro S_hi' hS_hi' p_z hp_z
  let S1 : FullSkel cfg := ⟨S_hi', S.qs2, S.os1⟩
  have hpart : (∑' z, p_z z * ∑' ar1, fullArenaPMF S1 ar1 * ψ z ar1) =
      ∑ c : Fin (2 ^ (cfg.desc 2).a), ∑' z, (if towerCoset cfg 2 z = c.val then p_z z else 0) *
        ∑' ar1, fullArenaPMF S1 ar1 * ψ z ar1 := by
    rw [← ennreal_tsum_sum]; refine tsum_congr fun z => ?_
    by_cases hpz : p_z z = 0
    · simp only [hpz, ite_self, zero_mul, Finset.sum_const_zero]
    · have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z
      rw [Finset.sum_eq_single ⟨towerCoset cfg 2 z, hc_lt⟩
        (fun c _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm)), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  rw [hpart]
  have hbad_le : (∑ c : Fin (2 ^ (cfg.desc 2).a), ∑' z, (if towerCoset cfg 2 z = c.val then p_z z else 0) *
        (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1)) ≤ ENNReal.ofReal (G.K 2 * G.babaiTail 2) := by
    rw [← ennreal_tsum_sum]
    have heq : (∑' z, ∑ c : Fin (2 ^ (cfg.desc 2).a), (if towerCoset cfg 2 z = c.val then p_z z else 0) *
          (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1)) =
        ∑' z, p_z z * (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1) :=
      tsum_congr fun z => by
        have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z
        rw [Finset.sum_eq_single ⟨towerCoset cfg 2 z, hc_lt⟩
          (fun c _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm)), zero_mul])
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    rw [heq]; exact G.badStore_prob_le (by decide : 1 ≤ 2) (by omega) hp_z
  have hper : ∀ c : Fin (2 ^ (cfg.desc 2).a),
      (∑' z, (if towerCoset cfg 2 z = c.val then p_z z else 0) * ∑' ar1, fullArenaPMF S1 ar1 * ψ z ar1) ≤
      cBad * (∑' z, (if towerCoset cfg 2 z = c.val then p_z z else 0) *
        (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1)) +
      ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c.val then pmfR p_z z else 0) *
        let Zp := ∑' z, if towerCoset cfg 2 z = c.val then pmfR p_z z else 0
        let pc := if h : 0 < Zp then condCosetPMF cfg 2 c.val p_z h
                  else G.idealCosetPMF 2 (by decide) (by omega) c
        let S' : FullSkel cfg :=
          if (S.qs2 c).length < cfg.fifoCap then ⟨S_hi', Function.update S.qs2 c (S.qs2 c ++ [pc]), S.os1⟩
          else S1
        ∑' ar', fullArenaPMF S' ar' * Φ ar' := fun c => by
    obtain ⟨hZp_pos, hcond_good⟩ := G.condCoset_isGood (by decide) (by omega) hp_z c
    let Zp := ∑' z, if towerCoset cfg 2 z = c.val then pmfR p_z z else 0
    let pc := condCosetPMF cfg 2 c.val p_z hZp_pos
    have hfac1 : (∑' z, (if towerCoset cfg 2 z = c.val then p_z z else 0) * ∑' ar1, fullArenaPMF S1 ar1 * ψ z ar1) =
        ENNReal.ofReal Zp * ∑' z, pc z * ∑' ar1, fullArenaPMF S1 ar1 * ψ z ar1 :=
      tsum_condCoset_eq cfg 2 c.val p_z hZp_pos (fun z => ∑' ar1, fullArenaPMF S1 ar1 * ψ z ar1)
    have hfac2 : (∑' z, (if towerCoset cfg 2 z = c.val then p_z z else 0) * (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1)) =
        ENNReal.ofReal Zp * ∑' z, pc z * (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1) :=
      tsum_condCoset_eq cfg 2 c.val p_z hZp_pos (fun z => if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1)
    rw [hfac1, hfac2]
    have hstep : (∑' z, pc z * ∑' ar1, fullArenaPMF S1 ar1 * ψ z ar1) ≤
        cBad * (∑' z, pc z * (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1)) +
        ∑' z, pc z * ∑' ar1, fullArenaPMF S1 ar1 *
          (if (ar1.fifo 2 c.val).length < cfg.fifoCap then Φ (ar1.setFifo 2 c.val (ar1.fifo 2 c.val ++ [z])) else Φ ar1) := by
      rw [← ENNReal.tsum_mul_left, ← tsum_add]
      refine tsum_le_tsum fun z => ?_
      by_cases hpz : pc z = 0
      · simp only [hpz, zero_mul, mul_zero, add_zero, le_refl]
      · have hzc := (hcond_good.1 z hpz).2
        have hinner : (∑' ar1, fullArenaPMF S1 ar1 * ψ z ar1) ≤
            cBad * (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1) +
            ∑' ar1, fullArenaPMF S1 ar1 *
              (if (ar1.fifo 2 c.val).length < cfg.fifoCap then Φ (ar1.setFifo 2 c.val (ar1.fifo 2 c.val ++ [z])) else Φ ar1) := by
          have hb : (∑' ar1, fullArenaPMF S1 ar1 * (cBad * (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1))) =
              cBad * (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1) := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          rw [← hb, ← tsum_add]
          refine tsum_le_tsum fun ar1 => ?_
          dsimp only [ψ]; rw [hzc]
          by_cases hlt : (ar1.fifo 2 c.val).length < cfg.fifoCap
          · rw [ite_eq_left hlt, ite_eq_left hlt, mul_add]
          · rw [ite_eq_right hlt, ite_eq_right hlt, ← mul_add]; exact mul_le_mul_of_nonneg_left (le_add_left le_rfl) zero_le
        calc pc z * ∑' ar1, fullArenaPMF S1 ar1 * ψ z ar1
            ≤ pc z * (cBad * (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1) +
              ∑' ar1, fullArenaPMF S1 ar1 *
                (if (ar1.fifo 2 c.val).length < cfg.fifoCap then Φ (ar1.setFifo 2 c.val (ar1.fifo 2 c.val ++ [z])) else Φ ar1)) :=
              mul_le_mul_of_nonneg_left hinner zero_le
          _ = cBad * (pc z * (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1)) +
              pc z * ∑' ar1, fullArenaPMF S1 ar1 *
                (if (ar1.fifo 2 c.val).length < cfg.fifoCap then Φ (ar1.setFifo 2 c.val (ar1.fifo 2 c.val ++ [z])) else Φ ar1) := by ring
    have hpush := push2_eval S1 c pc Φ
    dsimp only [S1] at hpush
    calc ENNReal.ofReal Zp * ∑' z, pc z * ∑' ar1, fullArenaPMF S1 ar1 * ψ z ar1
        ≤ ENNReal.ofReal Zp * (cBad * (∑' z, pc z * (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1)) +
            ∑' z, pc z * ∑' ar1, fullArenaPMF S1 ar1 *
              (if (ar1.fifo 2 c.val).length < cfg.fifoCap then Φ (ar1.setFifo 2 c.val (ar1.fifo 2 c.val ++ [z])) else Φ ar1)) :=
          mul_le_mul_of_nonneg_left hstep zero_le
      _ = cBad * (ENNReal.ofReal Zp * ∑' z, pc z * (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1)) +
          ENNReal.ofReal Zp * ∑' z, pc z * ∑' ar1, fullArenaPMF S1 ar1 *
            (if (ar1.fifo 2 c.val).length < cfg.fifoCap then Φ (ar1.setFifo 2 c.val (ar1.fifo 2 c.val ++ [z])) else Φ ar1) := by ring
      _ = cBad * (ENNReal.ofReal Zp * ∑' z, pc z * (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1)) +
          ENNReal.ofReal Zp * ∑' ar', fullArenaPMF
            (if (S.qs2 c).length < cfg.fifoCap then ⟨S_hi', Function.update S.qs2 c (S.qs2 c ++ [if h : 0 < Zp then condCosetPMF cfg 2 c.val p_z h else G.idealCosetPMF 2 (by decide) (by omega) c]), S.os1⟩ else S1) ar' * Φ ar' := by
          rw [dite_eq_left hZp_pos]; exact congrArg (_ + ENNReal.ofReal Zp * ·) hpush
  calc (∑ c : Fin (2 ^ (cfg.desc 2).a), ∑' z, (if towerCoset cfg 2 z = c.val then p_z z else 0) *
          ∑' ar1, fullArenaPMF S1 ar1 * ψ z ar1)
      ≤ cBad * (∑ c : Fin (2 ^ (cfg.desc 2).a), ∑' z, (if towerCoset cfg 2 z = c.val then p_z z else 0) *
          (if towerStoreCheck cfg 2 z then (0 : ℝ≥0∞) else 1)) +
        ∑ c : Fin (2 ^ (cfg.desc 2).a), ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c.val then pmfR p_z z else 0) * _ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun c _ => hper c
    _ ≤ cBad * ENNReal.ofReal (G.K 2 * G.babaiTail 2) + (B + cBad * G.hiBadRem S_hi' 3) :=
        add_le_add (mul_le_mul_of_nonneg_left hbad_le zero_le) (hB S_hi' hS_hi' p_z hp_z)
    _ = (B + cBad * ENNReal.ofReal (G.K 2 * G.babaiTail 2)) + cBad * G.hiBadRem S_hi' 3 := by ring

theorem idealSupply2_eval_os1 (S : FullSkel cfg) (hS : G.fullSkelValid S)
    (F : TowerArenaState cfg.m → ℝ≥0∞) (B : ℝ≥0∞)
    (hF : ∀ S' : FullSkel cfg, G.fullSkelValid S' → S'.os1 = S.os1 →
      (∑' ar', fullArenaPMF S' ar' * F ar') ≤ B) :
    (∑' ar, fullArenaPMF S ar * ∑' s, G.idealSupplyOne 2 ar s * F s.ar) ≤ B := by
  have hLf4 := G.hValid.hLf4
  have h := G.idealSupply2_full_eval 0 S hS F B ?_
  · simpa only [zero_mul, zero_add, add_zero] using h
  intro S_hi' hS_hi' p_z hp_z; simp only [zero_mul, add_zero]
  calc (∑ c : Fin (2 ^ (cfg.desc 2).a), ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c.val then pmfR p_z z else 0) * _)
      ≤ ∑ c : Fin (2 ^ (cfg.desc 2).a), ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c.val then pmfR p_z z else 0) * B := by
        refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ zero_le
        have hSv := G.supply2_push_valid S hS S_hi' hS_hi' p_z hp_z c; dsimp only at hSv
        exact hF _ hSv (by split_ifs <;> rfl)
    _ = B := by rw [← Finset.sum_mul, sum_coset_pmfR_eq_one G.hValid (l := 2) (by decide) (by omega) p_z, one_mul]

noncomputable def dem2PMF (s1 s2 dem : IdealRes cfg.m) : PMF (IdealRes cfg.m) :=
  let c := towerCoset cfg 2 dem.w
  match dem.ar.fifo 2 c with
  | wOld :: rest => PMF.pure (⟨fun j => (dem.w j + wOld j) / 2, dem.ar.setFifo 2 c rest,
      s1.uf2 + s2.uf2 + dem.uf2,
      s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
  | [] => if hc : c < 2 ^ (cfg.desc 2).a then
      (G.idealCosetPMF 2 (by decide) (by have := G.hValid.hLf4; omega) ⟨c, hc⟩).map fun (wOld : Fin cfg.m → ℤ) =>
        (⟨fun j => (dem.w j + wOld j) / 2, dem.ar,
         s1.uf2 + s2.uf2 + dem.uf2 + 1,
         s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
    else PMF.pure (⟨0, dem.ar, s1.uf2 + s2.uf2 + dem.uf2 + 1,
      s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)

theorem idealSample2_bind_eq (ar : TowerArenaState cfg.m) :
    G.idealSample 2 ar =
      (G.idealSupplyOne 2 ar).bind fun s1 =>
        (G.idealSupplyOne 2 s1.ar).bind fun s2 =>
          (G.idealSample 3 s2.ar).bind (G.dem2PMF s1 s2) := by
  have hLf4 := G.hValid.hLf4
  conv_lhs => unfold idealSample
  rw [dite_eq_right (by omega : ¬cfg.L_f < 2), dite_eq_right (by decide : ¬(3 ≤ 2))]
  exact congrArg (PMF.bind (G.idealSupplyOne 2 ar)) (funext fun s1 =>
    congrArg (PMF.bind (G.idealSupplyOne 2 s1.ar)) (funext fun s2 =>
      congrArg (PMF.bind (G.idealSample 3 s2.ar)) (funext fun dem => by
        dsimp only [dem2PMF]; cases dem.ar.fifo 2 (towerCoset cfg 2 dem.w) with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          by_cases hc : towerCoset cfg 2 dem.w < 2 ^ (cfg.desc 2).a
          · simp only [hc, show 1 ≤ 2 by decide, and_self, ↓reduceDIte, ↓reduceIte]
          · simp only [hc, and_false, ↓reduceDIte])))

theorem recomb_c2 (p_Z : PMF (Fin cfg.m → ℤ))
    (p_s2 : Fin (2 ^ (cfg.desc 2).a) → PMF (Fin cfg.m → ℤ))
    (gW : (Fin cfg.m → ℤ) → ℝ≥0∞) :
    let p_W : PMF (Fin cfg.m → ℤ) := p_Z.bind fun z =>
      let c2 := towerCoset cfg 2 z
      if hc : c2 < 2 ^ (cfg.desc 2).a then (p_s2 ⟨c2, hc⟩).map fun zOld j => (z j + zOld j) / 2 else PMF.pure 0
    (∑' z, p_Z z * ∑' wOld, p_s2 ⟨towerCoset cfg 2 z, towerCoset_lt G.hValid (by decide) (by have := G.hValid.hLf4; omega) z⟩ wOld *
        gW (fun j => (z j + wOld j) / 2)) =
    ∑' w, p_W w * gW w := by
  have hLf4 := G.hValid.hLf4
  intro p_W; symm; classical
  trans (∑' w, ∑' z, p_Z z * ((if hc : towerCoset cfg 2 z < 2 ^ (cfg.desc 2).a then
      (p_s2 ⟨towerCoset cfg 2 z, hc⟩).map fun zOld j => (z j + zOld j) / 2 else PMF.pure 0) w * gW w))
  · exact tsum_congr fun w => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun z => mul_assoc _ _ _
  rw [tsum_comm]; refine tsum_congr fun z => ?_
  rw [ENNReal.tsum_mul_left]; refine congrArg (p_Z z * ·) ?_
  have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z
  rw [dite_eq_left hc_lt]
  trans (∑' w, ∑' wOld, (if w = fun j => (z j + wOld j) / 2 then p_s2 ⟨towerCoset cfg 2 z, hc_lt⟩ wOld else 0) * gW w)
  · exact tsum_congr fun w => by
      rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun _ => by convert rfl
  rw [tsum_comm]; exact tsum_congr fun wOld => by rw [tsum_eq_single _ (fun w hw => by rw [ite_eq_right hw, zero_mul]), ite_eq_left rfl]

theorem comb_lvlMem (G : GoodTowerData cfg sb isShort) {l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) (c : Fin (2 ^ (cfg.desc l).a))
    {w1 w2 : Fin cfg.m → ℤ} (hw1 : cfg.lvlMem (l + 1) w1) (hw2 : cfg.lvlMem (l + 1) w2)
    (hc1 : towerCoset cfg l w1 = c.val) (hc2 : towerCoset cfg l w2 = c.val) :
    cfg.lvlMem l (fun j => (w1 j + w2 j) / 2) := by
  obtain ⟨u1, hu1, _⟩ := G.hcos_rep l hl1 hlL c w1 hw1 hc1
  obtain ⟨u2, hu2, _⟩ := G.hcos_rep l hl1 hlL c w2 hw2 hc2
  have hrep_l := G.hLvlMono l hl1 hlL _ (G.hrep_mem l hl1 hlL c)
  have heq : (fun j => (w1 j + w2 j) / 2) = fun j => (G.rep l hl1 hlL c j + u1.val j) + u2.val j :=
    funext fun j => by rw [hu1 j, hu2 j]; omega
  rw [heq]
  have hadd := G.hLvlAdd (l - 1) (by omega)
  rw [show l - 1 + 1 = l by omega] at hadd
  exact hadd _ _ (hadd _ _ hrep_l u1.2) u2.2

theorem idealCoset_summable_pub (l : ℕ) (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) (c : Fin (2 ^ (cfg.desc l).a)) :
    Summable fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
      gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j)) :=
  Summable.comp_injective
    (f := fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} => gaussianRho (G.s l) (G.emb w.val))
    (i := fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} =>
      ⟨fun j => G.rep l hl1 hlL c j + 2 * u.val j, (G.hrep_shift l hl1 hlL c u).1⟩)
    (G.hZ_sum l hlL).summable (fun u1 u2 heq => Subtype.ext (funext fun j => by
      have hj : G.rep l hl1 hlL c j + 2 * u1.val j = G.rep l hl1 hlL c j + 2 * u2.val j :=
        congrFun (congrArg Subtype.val heq) j
      omega))

theorem idealCoset1_summable (c : Fin (2 ^ (cfg.desc 1).a)) :
    Summable fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem 1 w} =>
      gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by have := G.hValid.hLf4; omega) c j + 2 * u.val j)) :=
  G.idealCoset_summable_pub 1 (by decide) (by have := G.hValid.hLf4; omega) c

theorem idealCoset1_tsum_pos (c : Fin (2 ^ (cfg.desc 1).a)) :
    0 < ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 1 w},
      gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by have := G.hValid.hLf4; omega) c j + 2 * u.val j)) := by
  have hLf4 := G.hValid.hLf4
  obtain ⟨u0, _⟩ := (G.hcos_rep 1 (by decide) (by omega) c (G.rep 1 (by decide) (by omega) c)
    (G.hrep_mem 1 (by decide) (by omega) c) (G.hrep_cos 1 (by decide) (by omega) c)).exists
  exact lt_of_lt_of_le (gaussianRho_pos _ _)
    ((G.idealCoset1_summable c).le_tsum u0 fun _ _ => (gaussianRho_pos _ _).le)

end GoodTowerData
end Submission.Tower
