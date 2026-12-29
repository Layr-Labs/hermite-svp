import Submission.Tower.TowerTrialLvl2

/-!
# Ideal FIFO-3 and FIFO-2 Underflow Bounds (`TowerTrialUF`)

Proves `idealTowerRun_uf3_le` and `idealTowerRun_uf2_le` with zero `sorry`, zero `native_decide`,
zero bare `by simp`, zero bare `linarith`.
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
-- Section 1: Shared FIFO Algebra & Adversarial-`p_d` SD Step
-- =====================================================================

/-- Exact 4-line adversarial-`p_d` 1-step Supply-Supply-Demand FIFO inequality. -/
theorem sd_adv_step {C : ℕ} {R p1 p2 p_min : ℝ}
    (hR1 : 1 ≤ R) (hR2 : R < 2) (hpm0 : 0 ≤ p_min)
    (hp1 : p_min ≤ p1) (hp1_1 : p1 ≤ 1) (hp2 : p_min ≤ p2) (hp2_1 : p2 ≤ 1)
    (q : ℕ) (hqC : q ≤ C) :
    let lam := R / 2
    let f : ℕ → ℝ := fun r => lam ^ r + (1 / lam - 1) * (R * p_min) * (lam ^ r - lam ^ C)
    let stepS2 : ℕ → ℝ := fun r => (1 - p2) * f r + p2 * f (min C (r + 1))
    (1 - p1) * stepS2 q + p1 * stepS2 (min C (q + 1)) ≤ lam ^ q := by
  intro lam f stepS2
  have hlam0 : 0 < lam := by dsimp only [lam]; linarith only [hR1]
  have hlam1 : lam < 1 := by dsimp only [lam]; linarith only [hR2]
  set x : ℝ := (1 - lam) * p_min
  have hx0 : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hlam1.le) hpm0
  have hx1 : x ≤ 1 := (mul_le_of_le_one_right (sub_nonneg.mpr hlam1.le) (hp1.trans hp1_1)).trans
    (by linarith only [hlam0] : 1 - lam ≤ 1)
  have hcoeff : (1 / lam - 1) * (R * p_min) = 2 * x := by
    dsimp only [lam, x]; field_simp [(by linarith only [hR1] : R ≠ 0)]
  let g : ℕ → ℝ := fun r => lam ^ r - lam ^ C
  have hg_nn : ∀ r ≤ C, 0 ≤ g r := fun r hr => sub_nonneg.mpr (pow_le_pow_of_le_one hlam0.le hlam1.le hr)
  have hf_eq : ∀ r, f r = lam ^ C + (1 + 2 * x) * g r := fun r => by dsimp only [f, g]; rw [hcoeff]; ring
  have hg_next : ∀ r ≤ C, g (min C (r + 1)) ≤ lam * g r := fun r hr => by
    dsimp only [g]
    by_cases hrc : r = C
    · rw [hrc, Nat.min_eq_left (by omega : C ≤ C + 1), sub_self, mul_zero]
    · rw [Nat.min_eq_right (by omega : r + 1 ≤ C), pow_succ']
      have : lam * lam ^ C ≤ lam ^ C := mul_le_of_le_one_left (pow_nonneg hlam0.le C) hlam1.le
      linarith only [this]
  have hS_g : ∀ (p : ℝ) (r : ℕ), p_min ≤ p → p ≤ 1 → r ≤ C →
      (1 - p) * g r + p * g (min C (r + 1)) ≤ (1 - x) * g r := fun p r hp hp1' hrC => by
    have h1 := add_le_add_left (mul_le_mul_of_nonneg_left (hg_next r hrC) (hpm0.trans hp)) ((1 - p) * g r)
    have h2 : (1 - p) * g r + p * (lam * g r) = (1 - (1 - lam) * p) * g r := by ring
    have h3 : (1 - (1 - lam) * p) * g r ≤ (1 - x) * g r :=
      mul_le_mul_of_nonneg_right (by dsimp only [x]; nlinarith only [hlam1, hp]) (hg_nn r hrC)
    linarith only [h1, h2, h3]
  have hS2_le : ∀ r ≤ C, stepS2 r ≤ lam ^ C + (1 + 2 * x) * ((1 - x) * g r) := fun r hrC => by
    dsimp only [stepS2]; rw [hf_eq r, hf_eq (min C (r + 1))]
    rw [show (1 - p2) * (lam ^ C + (1 + 2 * x) * g r) + p2 * (lam ^ C + (1 + 2 * x) * g (min C (r + 1))) =
        lam ^ C + (1 + 2 * x) * ((1 - p2) * g r + p2 * g (min C (r + 1))) by ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hS_g p2 r hp2 hp2_1 hrC) (by linarith only [hx0])) _
  have h1 := add_le_add
    (mul_le_mul_of_nonneg_left (hS2_le q hqC) (sub_nonneg.mpr hp1_1))
    (mul_le_mul_of_nonneg_left (hS2_le (min C (q + 1)) (Nat.min_le_left _ _)) (hpm0.trans hp1))
  rw [show (1 - p1) * (lam ^ C + (1 + 2 * x) * ((1 - x) * g q)) +
        p1 * (lam ^ C + (1 + 2 * x) * ((1 - x) * g (min C (q + 1)))) =
      lam ^ C + (1 + 2 * x) * (1 - x) * ((1 - p1) * g q + p1 * g (min C (q + 1))) by ring] at h1
  have h2 := mul_le_mul_of_nonneg_left (hS_g p1 q hp1 hp1_1 hqC)
    (mul_nonneg (by linarith only [hx0] : 0 ≤ 1 + 2 * x) (sub_nonneg.mpr hx1))
  have hpoly : (1 + 2 * x) * (1 - x) * (1 - x) ≤ 1 := by
    have hid : 1 - (1 + 2 * x) * (1 - x) * (1 - x) = x ^ 2 * (3 - 2 * x) := by ring
    have hnn : 0 ≤ x ^ 2 * (3 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith only [hx1])
    linarith only [hid, hnn]
  have h3 : (1 + 2 * x) * (1 - x) * ((1 - x) * g q) ≤ g q := by
    calc (1 + 2 * x) * (1 - x) * ((1 - x) * g q)
        = ((1 + 2 * x) * (1 - x) * (1 - x)) * g q := by ring
      _ ≤ 1 * g q := mul_le_mul_of_nonneg_right hpoly (hg_nn q hqC)
      _ = g q := one_mul _
  have hfin : lam ^ C + g q = lam ^ q := by dsimp only [g]; ring
  linarith only [h1, h2, h3, hfin]

/-- Generic 1-step `supply` contraction for `g(r) = lam^r - lam^C`. -/
theorem supply_g_step {C : ℕ} {lam p p_min : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hpm0 : 0 ≤ p_min) (hp : p_min ≤ p) {r : ℕ} (hr : r ≤ C) :
    (1 - p) * (lam ^ r - lam ^ C) + p * (lam ^ min C (r + 1) - lam ^ C) ≤
      (1 - (1 - lam) * p_min) * (lam ^ r - lam ^ C) := by
  have hg_next : lam ^ min C (r + 1) - lam ^ C ≤ lam * (lam ^ r - lam ^ C) := by
    by_cases hrc : r = C
    · rw [hrc, Nat.min_eq_left (by omega : C ≤ C + 1), sub_self, mul_zero]
    · rw [Nat.min_eq_right (by omega : r + 1 ≤ C), pow_succ']
      have : lam * lam ^ C ≤ lam ^ C := mul_le_of_le_one_left (pow_nonneg hlam0.le C) hlam1.le
      linarith only [this]
  have h1 := add_le_add_left (mul_le_mul_of_nonneg_left hg_next (hpm0.trans hp)) ((1 - p) * (lam ^ r - lam ^ C))
  have h2 : (1 - p) * (lam ^ r - lam ^ C) + p * (lam * (lam ^ r - lam ^ C)) = (1 - (1 - lam) * p) * (lam ^ r - lam ^ C) := by ring
  have h3 : (1 - (1 - lam) * p) * (lam ^ r - lam ^ C) ≤ (1 - (1 - lam) * p_min) * (lam ^ r - lam ^ C) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hlam1, hp]) (sub_nonneg.mpr (pow_le_pow_of_le_one hlam0.le hlam1.le hr))
  linarith only [h1, h2, h3]

/-- Averaging identity for single-coordinate FIFO-push sum. -/
theorem sum_push_avg {N C : ℕ} (lens : Fin N → ℕ) (h : Fin N → ℕ → ℝ) (p : Fin N → ℝ) (hp1 : ∑ c, p c = 1) :
    (∑ c : Fin N, p c * ∑ c', h c' (if c' = c then min C (lens c + 1) else lens c')) =
    ∑ c' : Fin N, ((1 - p c') * h c' (lens c') + p c' * h c' (min C (lens c' + 1))) := by
  have hpt : ∀ c : Fin N, (∑ c', h c' (if c' = c then min C (lens c + 1) else lens c')) =
      (∑ c', h c' (lens c')) + (h c (min C (lens c + 1)) - h c (lens c)) := fun c => by
    have h1 := Finset.add_sum_erase Finset.univ (fun c' => h c' (if c' = c then min C (lens c + 1) else lens c')) (Finset.mem_univ c)
    have h2 := Finset.add_sum_erase Finset.univ (fun c' => h c' (lens c')) (Finset.mem_univ c)
    have heq : ∑ c' ∈ Finset.univ.erase c, h c' (if c' = c then min C (lens c + 1) else lens c') =
        ∑ c' ∈ Finset.univ.erase c, h c' (lens c') :=
      Finset.sum_congr rfl fun c' hc' => by rw [ite_eq_right (Finset.mem_erase.mp hc').1]
    rw [← h1, ← h2, ite_eq_left rfl, heq]; ring
  simp_rw [hpt, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun c _ => by ring

theorem coset_prob_bds_real (l : ℕ) (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f)
    {Kval : ℝ} {p : PMF (Fin cfg.m → ℤ)} (hp : G.IsGoodLvlDist l Kval p)
    (c : Fin (2 ^ (cfg.desc l).a)) :
    let qc := (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
      gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j))) / G.Z l
    qc / Kval ≤ (∑' w, if towerCoset cfg l w = c.val then pmfR p w else 0) ∧
    (∑' w, if towerCoset cfg l w = c.val then pmfR p w else 0) ≤ Kval * qc := by
  intro qc
  have hq_sum : Summable (fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} =>
      gaussianRho (G.s l) (G.emb w.val) / G.Z l) := (G.hZ_sum l hlL).summable.div_const _
  have hq_one : (∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w},
      gaussianRho (G.s l) (G.emb w.val) / G.Z l) = 1 := by
    rw [tsum_div_const, (G.hZ_sum l hlL).tsum_eq, div_self (G.hZ_pos l hlL).ne']
  have hpt := hp.2.pointwise_bounds (fun _ => div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos l hlL).le)
    ((pmfR_summable p).subtype _) hq_sum (tsum_pmfR_subtype (cfg.lvlMem (l + 1)) p hp.1) hq_one
  have hK_nn : 0 ≤ 1 / Kval := by
    by_contra hK; push Not at hK
    have c0 : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} := ⟨G.rep l hl1 hlL c, G.hrep_mem l hl1 hlL c⟩
    have hq0 : 0 < gaussianRho (G.s l) (G.emb c0.val) / G.Z l := div_pos (gaussianRho_pos _ _) (G.hZ_pos l hlL)
    have hKn : Kval < 0 := by rwa [one_div, inv_lt_zero] at hK
    have ⟨_, hhi⟩ := hpt c0
    have : Kval * (gaussianRho (G.s l) (G.emb c0.val) / G.Z l) < 0 := mul_neg_of_neg_of_pos hKn hq0
    linarith only [hhi, this, pmfR_nonneg p c0.val]
  have hcb := G.coset_prob_bounds_of_pt hl1 hlL hp.1 hK_nn hpt c
  exact ⟨by simpa only [one_div_mul_eq_div] using hcb.1, hcb.2⟩

theorem sum_coset_real_eq_one (hValid : cfg.Valid sb) {l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) (p : PMF (Fin cfg.m → ℤ)) :
    (∑ c : Fin (2 ^ (cfg.desc l).a), ∑' w, if towerCoset cfg l w = c.val then pmfR p w else 0) = 1 := by
  have hnn : ∀ c : Fin (2 ^ (cfg.desc l).a), 0 ≤ ∑' w, if towerCoset cfg l w = c.val then pmfR p w else 0 :=
    fun _ => tsum_nonneg fun w => by split_ifs <;> [exact pmfR_nonneg p w; exact le_rfl]
  have h := sum_coset_pmfR_eq_one hValid hl1 hlL p
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => hnn c), ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun c _ => hnn c) (by norm_num)).mp h

theorem coset_real_nn {l : ℕ} (p : PMF (Fin cfg.m → ℤ)) (c : Fin (2 ^ (cfg.desc l).a)) :
    0 ≤ ∑' w, if towerCoset cfg l w = c.val then pmfR p w else 0 :=
  tsum_nonneg fun w => by split_ifs <;> [exact pmfR_nonneg p w; exact le_rfl]

theorem coset_real_le_one (hValid : cfg.Valid sb) {l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f)
    (p : PMF (Fin cfg.m → ℤ)) (c : Fin (2 ^ (cfg.desc l).a)) :
    (∑' w, if towerCoset cfg l w = c.val then pmfR p w else 0) ≤ 1 := by
  calc _ ≤ ∑ c' : Fin (2 ^ (cfg.desc l).a), ∑' w, if towerCoset cfg l w = c'.val then pmfR p w else 0 :=
        Finset.single_le_sum (fun c' _ => coset_real_nn p c') (Finset.mem_univ c)
    _ = 1 := sum_coset_real_eq_one hValid hl1 hlL p

theorem idealCoset_le_one (l : ℕ) (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) (c : Fin (2 ^ (cfg.desc l).a)) :
    (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem l w},
      gaussianRho (G.s l) (G.emb (fun j => G.rep l hl1 hlL c j + 2 * u.val j))) / G.Z l ≤ 1 := by
  have hs := (G.hZ_sum l hlL).summable
  let f' : {w : Fin cfg.m → ℤ // cfg.lvlMem l w} → {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} :=
    fun u => ⟨fun j => G.rep l hl1 hlL c j + 2 * u.val j, (G.hrep_shift l hl1 hlL c u).1⟩
  have hinj : Function.Injective f' := fun u1 u2 h => Subtype.ext <| funext fun j => by
    have hj := congrFun (congrArg Subtype.val h) j; dsimp only [f'] at hj; omega
  exact (div_le_one (G.hZ_pos l hlL)).mpr <| by
    rw [← (G.hZ_sum l hlL).tsum_eq]
    exact (Summable.comp_injective (f := fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} => gaussianRho (G.s l) (G.emb w.val)) hs hinj).tsum_le_tsum_of_inj f' hinj (fun _ _ => (gaussianRho_pos _ _).le) (fun _ => le_rfl) hs

theorem pop3_valid (S : FullSkel cfg) (hS : G.fullSkelValid S) (S_hi' : HiSkel cfg)
    (hShi : G.hiSkelValid S_hi') (c : Fin (2 ^ (cfg.desc 3).a)) :
    G.fullSkelValid ⟨S_hi', Function.update S.qs3 c (S.qs3 c).tail, S.qs2, S.os1⟩ := by
  refine ⟨hShi, fun c' => ?_, hS.2.2.1, hS.2.2.2⟩
  by_cases hc : c' = c
  · subst hc; dsimp only; rw [Function.update_self]
    cases hq : S.qs3 c' with
    | nil => exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
    | cons p rest =>
      have ⟨hl, hp⟩ := hS.2.1 c'; rw [hq] at hl hp
      exact ⟨by simp only [List.length_cons] at hl; dsimp only [List.tail]; omega, fun x hx => hp x (List.mem_cons_of_mem p hx)⟩
  · dsimp only; rw [Function.update_of_ne hc]; exact hS.2.1 c'

theorem pop2_valid (S : FullSkel cfg) (hS : G.fullSkelValid S) (c : Fin (2 ^ (cfg.desc 2).a)) :
    G.fullSkelValid ⟨S.hi, S.qs3, Function.update S.qs2 c (S.qs2 c).tail, S.os1⟩ := by
  refine ⟨hS.1, hS.2.1, fun c' => ?_, hS.2.2.2⟩
  by_cases hc : c' = c
  · subst hc; dsimp only; rw [Function.update_self]
    cases hq : S.qs2 c' with
    | nil => exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
    | cons p rest =>
      have ⟨hl, hp⟩ := hS.2.2.1 c'; rw [hq] at hl hp
      exact ⟨by simp only [List.length_cons] at hl; dsimp only [List.tail]; omega, fun x hx => hp x (List.mem_cons_of_mem p hx)⟩
  · dsimp only; rw [Function.update_of_ne hc]; exact hS.2.2.1 c'

theorem fullSkel_setOneSlot1_valid (S : FullSkel cfg) (hS : G.fullSkelValid S)
    (c : ℕ) (v : Option (Fin cfg.m → ℤ))
    (hv : ∀ w, v = some w → c < 2 ^ (cfg.desc 1).a ∧ cfg.lvlMem 2 w ∧ towerCoset cfg 1 w = c) :
    G.fullSkelValid ⟨S.hi, S.qs3, S.qs2, Function.update S.os1 c v⟩ :=
  ⟨hS.1, hS.2.1, hS.2.2.1, fun c' w h => by
    dsimp only at h
    by_cases hc : c' = c
    · subst hc; rw [Function.update_self] at h; exact hv w h
    · rw [Function.update_of_ne hc] at h; exact hS.2.2.2 c' w h⟩

-- =====================================================================
-- Section 2: `idealTowerRun_uf3_le`
-- =====================================================================

noncomputable def lam3 : ℝ := G.K 3 ^ 2 / 2
noncomputable def lam2 : ℝ := G.K 3 ^ 4 / 2

theorem lam3_bds : 0 < G.lam3 ∧ G.lam3 < 1 := by
  have h1 : 1 ≤ G.K 3 ^ 2 := one_le_pow₀ G.K3_ge1
  have h2 : G.K 3 ^ 2 ≤ G.K 3 ^ 4 := pow_le_pow_right₀ G.K3_ge1 (by decide)
  have h3 := G.hR2_lt2; unfold lam3; exact ⟨by linarith only [h1], by linarith only [h2, h3]⟩

theorem lam2_bds : 0 < G.lam2 ∧ G.lam2 < 1 := by
  have h1 : 1 ≤ G.K 3 ^ 4 := one_le_pow₀ G.K3_ge1
  have h3 := G.hR2_lt2; unfold lam2; exact ⟨by linarith only [h1], by linarith only [h3]⟩

private noncomputable def pot3 (S : FullSkel cfg) : ℝ≥0∞ :=
  ENNReal.ofReal ((G.lam3 / (1 - G.lam3)) * ∑ c : Fin (2 ^ (cfg.desc 3).a), G.lam3 ^ (S.qs3 c).length)

/-- Reusable Level-3 `idealSample 3` step with arbitrary `K2_fc`-valid continuation `Φ`. -/
private theorem idealSample3_pot3_cont (S : FullSkel cfg) (hS : G.fullSkelValid S)
    (Φ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞) (cRem : ℝ≥0∞)
    (hΦ : ∀ (S2 : FullSkel cfg), G.fullSkelValid S2 →
      ∀ (S_hi' : HiSkel cfg), G.hiSkelValid S_hi' →
      ∀ (c3 : Fin (2 ^ (cfg.desc 3).a)) (p_Z : PMF (Fin cfg.m → ℤ)),
        G.IsGoodLvlDist 2 G.K2_fc p_Z →
        let S_pop : FullSkel cfg := ⟨S_hi', Function.update S2.qs3 c3 (S2.qs3 c3).tail, S2.qs2, S2.os1⟩
        (∑' z, p_Z z * ∑' ar', fullArenaPMF S_pop ar' * Φ z ar') ≤ G.pot3 S_pop + cRem) :
    (∑' ar, fullArenaPMF S ar * ∑' r, G.idealSample 3 ar r * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar)) ≤
      G.pot3 S + cRem + ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := by
  have hLf4 := G.hValid.hLf4
  have hK3 := G.K3_ge1; have hK3p := G.K3_pos
  have ⟨hl0, hl1⟩ := G.lam3_bds
  have hR1 : 1 ≤ G.K 3 ^ 2 := one_le_pow₀ hK3
  set lam := G.lam3; set wFac : ℝ := lam / (1 - lam)
  have hwFac0 : 0 < wFac := div_pos hl0 (sub_pos.mpr hl1)
  have hwf_inv : wFac * (1 / lam - 1) = 1 := by dsimp only [wFac]; field_simp [hl0.ne', (sub_pos.mpr hl1).ne']
  let qc3 : Fin (2 ^ (cfg.desc 3).a) → ℝ := fun c =>
    (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w},
      gaussianRho (G.s 3) (G.emb (fun j => G.rep 3 (by decide) (by omega) c j + 2 * u.val j))) / G.Z 3
  let pMin3 : Fin (2 ^ (cfg.desc 3).a) → ℝ := fun c => qc3 c / G.K 3
  have hpMin3_nn : ∀ c, 0 ≤ pMin3 c := fun c =>
    div_nonneg (div_nonneg (tsum_nonneg fun _ => (gaussianRho_pos _ _).le) (G.hZ_pos 3 (by omega)).le) hK3p.le
  have hpMin3_1 : ∀ c, pMin3 c ≤ 1 := fun c => (div_le_one hK3p).mpr ((G.idealCoset_le_one 3 (by decide) (by omega) c).trans hK3)
  let f3 : Fin (2 ^ (cfg.desc 3).a) → ℕ → ℝ := fun c r =>
    lam ^ r + (1 / lam - 1) * (G.K 3 ^ 2 * pMin3 c) * (lam ^ r - lam ^ cfg.fifoCap)
  have hf3_nn : ∀ c r, r ≤ cfg.fifoCap → 0 ≤ f3 c r := fun c r hr => by
    have hge := sub_nonneg.mpr (pow_le_pow_of_le_one hl0.le hl1.le hr)
    have hinv := sub_nonneg.mpr ((one_le_div hl0).mpr hl1.le)
    dsimp only [f3]; have := hpMin3_nn c; positivity
  let G2 : (Fin (2 ^ (cfg.desc 3).a) → ℕ) → ℝ := fun lens => wFac * ∑ c, f3 c (lens c)
  let G1 : (Fin (2 ^ (cfg.desc 3).a) → ℕ) → ℝ := fun lens =>
    wFac * ∑ c, (lam ^ cfg.fifoCap + (1 + 2 * ((1 - lam) * pMin3 c)) * (1 - (1 - lam) * pMin3 c) * (lam ^ lens c - lam ^ cfg.fifoCap))
  have hG2_nn : ∀ lens, (∀ c, lens c ≤ cfg.fifoCap) → 0 ≤ G2 lens := fun lens hcap =>
    mul_nonneg hwFac0.le (Finset.sum_nonneg fun c _ => hf3_nn c (lens c) (hcap c))
  have hG1_nn : ∀ lens, (∀ c, lens c ≤ cfg.fifoCap) → 0 ≤ G1 lens := fun lens hcap =>
    mul_nonneg hwFac0.le (Finset.sum_nonneg fun c _ => by
      have hge := sub_nonneg.mpr (pow_le_pow_of_le_one hl0.le hl1.le (hcap c))
      have hx1 : (1 - lam) * pMin3 c ≤ 1 := (mul_le_of_le_one_right (sub_nonneg.mpr hl1.le) (hpMin3_1 c)).trans (by linarith only [hl0])
      have := hpMin3_nn c; positivity)
  have hpot_add : ∀ (S2 : FullSkel cfg) (c : Fin (2 ^ (cfg.desc 3).a)),
      let S_pop : FullSkel cfg := ⟨S2.hi, Function.update S2.qs3 c (S2.qs3 c).tail, S2.qs2, S2.os1⟩
      ((if (S2.qs3 c).length = 0 then (1 : ℝ≥0∞) else 0) + G.pot3 S_pop) =
        ENNReal.ofReal (wFac * (∑ c', lam ^ (S2.qs3 c').length) + lam ^ (S2.qs3 c).length) := fun S2 c => by
    dsimp only; unfold pot3
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun c' : Fin (2 ^ (cfg.desc 3).a) => lam ^ (Function.update S2.qs3 c (S2.qs3 c).tail c').length) (Finset.mem_univ c)
    have hsplit2 := Finset.add_sum_erase Finset.univ (fun c' : Fin (2 ^ (cfg.desc 3).a) => lam ^ (S2.qs3 c').length) (Finset.mem_univ c)
    have heq_er : ∑ c' ∈ Finset.univ.erase c, lam ^ (Function.update S2.qs3 c (S2.qs3 c).tail c').length =
        ∑ c' ∈ Finset.univ.erase c, lam ^ (S2.qs3 c').length :=
      Finset.sum_congr rfl fun c' hc' => by rw [Function.update_of_ne (Finset.mem_erase.mp hc').1]
    cases hq : S2.qs3 c with
    | nil =>
      simp only [List.length_nil, ↓reduceIte, pow_zero]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hwFac0.le (Finset.sum_nonneg fun _ _ => pow_nonneg hl0.le _))]
      refine congrArg ENNReal.ofReal ?_
      rw [hq] at hsplit1 hsplit2 heq_er; dsimp only [List.tail] at hsplit1 heq_er ⊢
      rw [← hsplit1, ← hsplit2, Function.update_self]; simp only [List.length_nil, pow_zero, heq_er]; ring
    | cons p rest =>
      simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
      refine congrArg ENNReal.ofReal ?_
      rw [hq] at hsplit1 hsplit2 heq_er; dsimp only [List.tail] at hsplit1 heq_er ⊢
      rw [← hsplit1, ← hsplit2, Function.update_self]; simp only [heq_er, List.length_cons, pow_succ]
      have h1m : 1 - G.lam3 ≠ 0 := (sub_pos.mpr hl1).ne'
      dsimp only [wFac, lam]; field_simp [h1m]; ring
  -- Unfold `idealSample 3` via `idealSample3_full_eval_uf`? Even simpler: define `h1`, `hdem`, and apply `idealSample3_full_eval_uf` to the `uf3 = 0` part!
  have hrew : (∑' ar, fullArenaPMF S ar * ∑' r, G.idealSample 3 ar r * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar)) =
      ∑' ar, fullArenaPMF S ar * ∑' r, G.idealSample 3 ar r * ((0 : ℝ≥0∞) * (r.badStore : ℝ≥0∞) + (1 : ℝ≥0∞) * (r.uf3 : ℝ≥0∞) + Φ r.w r.ar) := by
    simp only [zero_mul, zero_add, one_mul]
  -- Actually `idealSample3_full_eval_uf` bounds `s1, s2` by sup, so we fold `idealSample 3` in 20 lines to keep `p1, p2` coupled via `sd_adv_step`!
  let contDem : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun w ar =>
    let c := towerCoset cfg 3 w
    if hc : c < 2 ^ (cfg.desc 3).a then
      match ar.fifo 3 c with
      | wOld :: rest => Φ (fun j => (w j + wOld j) / 2) (ar.setFifo 3 c rest)
      | [] => 1 + ∑' wOld, G.idealCosetPMF 3 (by decide) (by omega) ⟨c, hc⟩ wOld * Φ (fun j => (w j + wOld j) / 2) ar
    else 1
  let contS2 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar2 => ∑' dem, G.idealSample 4 ar2 dem * contDem dem.w dem.ar
  let contS1 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar1 => ∑' s2, G.idealSupplyOne 3 ar1 s2 * contS2 s2.ar
  have huf3_zero : ∀ (lvl : ℕ) (hl4 : 4 ≤ lvl) (ar : TowerArenaState cfg.m) (r : IdealRes cfg.m),
      G.idealSample lvl ar r ≠ 0 → r.uf3 = 0 := by
    intro lvl hl4 ar
    induction hpair : (cfg.L_f + 1 - lvl, 2 ^ (cfg.desc lvl).a - ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a))
      using WellFounded.induction (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
      generalizing lvl ar with
    | h p ih =>
      intro r hr; unfold idealSample at hr
      by_cases htop : cfg.L_f < lvl
      · simp only [htop, ↓reduceDIte] at hr; rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hr
        rcases hr with ⟨_, _, rfl⟩; rfl
      · simp only [htop, hl4, ↓reduceDIte] at hr; rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hr
        rcases hr with ⟨r1, hr1, hr2⟩
        have h1 := ih _ (by rw [← hpair]; exact Prod.Lex.left _ _ (show cfg.L_f + 1 - (lvl + 1) < cfg.L_f + 1 - lvl by omega)) (lvl + 1) (by omega) ar rfl r1 ((PMF.mem_support_iff _ _).mp hr1)
        cases hos : r1.ar.oneSlot lvl (towerCoset cfg lvl r1.w) with
        | some _ => rw [hos] at hr2; rw [PMF.mem_support_pure_iff] at hr2; subst hr2; exact h1
        | none =>
          rw [hos] at hr2; dsimp only at hr2
          by_cases hdec : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a)
          · rw [dite_eq_left hdec, PMF.mem_support_map_iff] at hr2; rcases hr2 with ⟨r2, hr2', rfl⟩
            have hle := oneSlotOcc_le (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)) lvl (2 ^ (cfg.desc lvl).a)
            have h2 := ih _ (by rw [← hpair]; exact Prod.Lex.right _ (show 2 ^ (cfg.desc lvl).a - (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < 2 ^ (cfg.desc lvl).a - ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) by omega)) lvl hl4 _ rfl r2 ((PMF.mem_support_iff _ _).mp hr2')
            dsimp only; rw [h1, h2]
          · rw [dite_eq_right hdec, PMF.mem_support_pure_iff] at hr2; subst hr2; exact h1
  have hsup_uf3 : ∀ ar s, G.idealSupplyOne 3 ar s ≠ 0 → s.uf3 = 0 := fun ar s hs => by
    unfold idealSupplyOne at hs; rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hs
    rcases hs with ⟨r, hr, rfl⟩; have h0 := huf3_zero 4 le_rfl ar r ((PMF.mem_support_iff _ _).mp hr)
    by_cases hlt : (r.ar.fifo 3 (towerCoset cfg 3 r.w)).length < cfg.fifoCap
    · dsimp only; rw [ite_eq_left hlt]; exact h0
    · dsimp only; rw [ite_eq_right hlt]; exact h0
  have hfold : ∀ ar, (∑' r, G.idealSample 3 ar r * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar)) =
      ∑' s1, G.idealSupplyOne 3 ar s1 * contS1 s1.ar := fun ar => by
    have hdef : G.idealSample 3 ar =
        (G.idealSupplyOne 3 ar).bind fun s1 =>
          (G.idealSupplyOne 3 s1.ar).bind fun s2 =>
            (G.idealSample 4 s2.ar).bind fun dem =>
              let c := towerCoset cfg 3 dem.w
              match dem.ar.fifo 3 c with
              | wOld :: rest => PMF.pure (⟨fun j => (dem.w j + wOld j) / 2, dem.ar.setFifo 3 c rest,
                  s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2,
                  s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
              | [] => if hc : c < 2 ^ (cfg.desc 3).a then
                  (G.idealCosetPMF 3 (by decide) (by omega) ⟨c, hc⟩).map fun (wOld : Fin cfg.m → ℤ) =>
                    (⟨fun j => (dem.w j + wOld j) / 2, dem.ar,
                     s1.uf3 + s2.uf3 + dem.uf3 + 1, s1.uf2 + s2.uf2 + dem.uf2,
                     s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
                else PMF.pure (⟨0, dem.ar, s1.uf3 + s2.uf3 + dem.uf3 + 1, s1.uf2 + s2.uf2 + dem.uf2 + 1,
                  s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m) := by
      conv_lhs => unfold idealSample
      rw [dite_eq_right (by omega : ¬cfg.L_f < 3), dite_eq_right (by decide : ¬(4 ≤ 3))]
      exact congrArg (PMF.bind (G.idealSupplyOne 3 ar)) (funext fun s1 =>
        congrArg (PMF.bind (G.idealSupplyOne 3 s1.ar)) (funext fun s2 =>
          congrArg (PMF.bind (G.idealSample 4 s2.ar)) (funext fun dem => by
            dsimp only
            cases dem.ar.fifo 3 (towerCoset cfg 3 dem.w) with
            | cons _ _ => rfl
            | nil =>
              dsimp only
              by_cases hc : towerCoset cfg 3 dem.w < 2 ^ (cfg.desc 3).a
              · simp only [hc, show 1 ≤ 3 by decide, and_self, ↓reduceDIte, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Nat.add_zero]
              · simp only [hc, and_false, ↓reduceDIte])))
    rw [hdef]; classical
    let d3 := fun (s1 s2 dem : IdealRes cfg.m) =>
      let c := towerCoset cfg 3 dem.w
      match dem.ar.fifo 3 c with
      | wOld :: rest => PMF.pure (⟨fun j => (dem.w j + wOld j) / 2, dem.ar.setFifo 3 c rest,
          s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2,
          s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
      | [] => if hc : c < 2 ^ (cfg.desc 3).a then
          (G.idealCosetPMF 3 (by decide) (by omega) ⟨c, hc⟩).map fun (wOld : Fin cfg.m → ℤ) =>
            (⟨fun j => (dem.w j + wOld j) / 2, dem.ar,
             s1.uf3 + s2.uf3 + dem.uf3 + 1, s1.uf2 + s2.uf2 + dem.uf2,
             s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
        else PMF.pure (⟨0, dem.ar, s1.uf3 + s2.uf3 + dem.uf3 + 1, s1.uf2 + s2.uf2 + dem.uf2 + 1,
          s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
    trans (∑' r : IdealRes cfg.m, ∑' s1 : IdealRes cfg.m, G.idealSupplyOne 3 ar s1 * (((G.idealSupplyOne 3 s1.ar).bind fun s2 => (G.idealSample 4 s2.ar).bind (d3 s1 s2)) r * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar)))
    · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s1 => mul_assoc _ _ _
    rw [tsum_comm]; refine tsum_congr fun s1 => ?_
    by_cases hs1 : G.idealSupplyOne 3 ar s1 = 0
    · simp only [hs1, zero_mul, tsum_zero]
    · have hu1 := hsup_uf3 ar s1 hs1
      rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 3 ar s1 * ·) ?_
      trans (∑' r : IdealRes cfg.m, ∑' s2 : IdealRes cfg.m, G.idealSupplyOne 3 s1.ar s2 * (((G.idealSample 4 s2.ar).bind (d3 s1 s2)) r * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar)))
      · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s2 => mul_assoc _ _ _
      rw [tsum_comm]; refine tsum_congr fun s2 => ?_
      by_cases hs2 : G.idealSupplyOne 3 s1.ar s2 = 0
      · simp only [hs2, zero_mul, tsum_zero]
      · have hu2 := hsup_uf3 s1.ar s2 hs2
        rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 3 s1.ar s2 * ·) ?_
        trans (∑' r : IdealRes cfg.m, ∑' dem : IdealRes cfg.m, G.idealSample 4 s2.ar dem * (d3 s1 s2 dem r * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar)))
        · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun dem => mul_assoc _ _ _
        rw [tsum_comm]; refine tsum_congr fun dem => ?_
        by_cases hdem : G.idealSample 4 s2.ar dem = 0
        · simp only [hdem, zero_mul, tsum_zero]
        · have hud := huf3_zero 4 le_rfl s2.ar dem hdem
          rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSample 4 s2.ar dem * ·) ?_
          have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 3) (by omega) dem.w
          dsimp only [d3, contDem]
          cases hq : dem.ar.fifo 3 (towerCoset cfg 3 dem.w) with
          | cons wOld rest =>
            simp only [hc_lt, ↓reduceDIte]
            rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul]
            dsimp only; rw [hu1, hu2, hud]; simp only [Nat.add_zero, Nat.cast_zero, zero_add]
          | nil =>
            rw [dite_eq_left hc_lt, dite_eq_left hc_lt]
            let mkR3 : (Fin cfg.m → ℤ) → IdealRes cfg.m := fun wOld =>
              ⟨fun j => (dem.w j + wOld j) / 2, dem.ar, s1.uf3 + s2.uf3 + dem.uf3 + 1, s1.uf2 + s2.uf2 + dem.uf2,
               s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩
            trans (∑' r : IdealRes cfg.m, ∑' wOld : Fin cfg.m → ℤ, (if r = mkR3 wOld then G.idealCosetPMF 3 (by decide) (by omega) ⟨towerCoset cfg 3 dem.w, hc_lt⟩ wOld else 0) * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar))
            · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
            rw [tsum_comm]
            have hinner : ∀ wOld : Fin cfg.m → ℤ, (∑' r : IdealRes cfg.m, (if r = mkR3 wOld then G.idealCosetPMF 3 (by decide) (by omega) ⟨towerCoset cfg 3 dem.w, hc_lt⟩ wOld else 0) * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar)) =
                G.idealCosetPMF 3 (by decide) (by omega) ⟨towerCoset cfg 3 dem.w, hc_lt⟩ wOld * 1 +
                G.idealCosetPMF 3 (by decide) (by omega) ⟨towerCoset cfg 3 dem.w, hc_lt⟩ wOld * Φ (fun j => (dem.w j + wOld j) / 2) dem.ar := fun wOld => by
              rw [tsum_eq_single (mkR3 wOld) (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]
              dsimp only [mkR3]; rw [hu1, hu2, hud]; simp only [Nat.zero_add, Nat.cast_one, mul_add]
            rw [tsum_congr hinner, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hfold ar)]
  have hdem : ∀ (S2 : FullSkel cfg), G.fullSkelValid S2 →
      (∑' ar2, fullArenaPMF S2 ar2 * contS2 ar2) ≤ ENNReal.ofReal (G2 (fun c => (S2.qs3 c).length)) + cRem + ENNReal.ofReal (lam ^ cfg.fifoCap) := fun S2 hS2 => by
    suffices h : (∑' ar2, fullArenaPMF S2 ar2 * ∑' dem, G.idealSample 4 ar2 dem * ((0 : ℝ≥0∞) * (dem.badStore : ℝ≥0∞) + contDem dem.w dem.ar)) ≤
        (ENNReal.ofReal (G2 (fun c => (S2.qs3 c).length)) + cRem + ENNReal.ofReal (lam ^ cfg.fifoCap)) + (0 : ℝ≥0∞) * (G.hiBadUnit 4 + G.hiBadRem S2.hi 4) by
      simpa only [zero_mul, zero_add, add_zero] using h
    refine G.idealSample4_full_eval 0 S2 hS2 contDem _ ?_
    intro S_hi' hS_hi' p_d hp_d; simp only [zero_mul, add_zero]
    let pd : Fin (2 ^ (cfg.desc 3).a) → ℝ := fun c => ∑' w, if towerCoset cfg 3 w = c.val then pmfR p_d w else 0
    have hpd_nn : ∀ c, 0 ≤ pd c := fun c => coset_real_nn p_d c
    have hpd_sum1 : ∑ c, pd c = 1 := sum_coset_real_eq_one G.hValid (by decide) (by omega) p_d
    have hpd_hi : ∀ c, pd c ≤ G.K 3 ^ 2 * pMin3 c := fun c => by
      calc pd c ≤ G.K 3 * qc3 c := (G.coset_prob_bds_real 3 (by decide) (by omega) hp_d c).2
        _ = G.K 3 ^ 2 * pMin3 c := by dsimp only [pMin3]; field_simp [hK3p.ne']
    have hpart : (∑' w, p_d w * ∑' ar', fullArenaPMF ⟨S_hi', S2.qs3, S2.qs2, S2.os1⟩ ar' * contDem w ar') =
        ∑ c : Fin (2 ^ (cfg.desc 3).a), ∑' w, (if towerCoset cfg 3 w = c.val then p_d w else 0) *
          ∑' ar', fullArenaPMF ⟨S_hi', S2.qs3, S2.qs2, S2.os1⟩ ar' * contDem w ar' := by
      rw [← ennreal_tsum_sum]; refine tsum_congr fun w => ?_
      have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 3) (by omega) w
      rw [Finset.sum_eq_single ⟨towerCoset cfg 3 w, hc_lt⟩
        (fun c _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm)), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    rw [hpart]
    have hper : ∀ c : Fin (2 ^ (cfg.desc 3).a),
        (∑' w, (if towerCoset cfg 3 w = c.val then p_d w else 0) * ∑' ar', fullArenaPMF ⟨S_hi', S2.qs3, S2.qs2, S2.os1⟩ ar' * contDem w ar') ≤
        ENNReal.ofReal (pd c) * (ENNReal.ofReal (wFac * (∑ c', lam ^ (S2.qs3 c').length) + lam ^ (S2.qs3 c).length) + cRem) := fun c => by
      obtain ⟨hZp_pos, hcond⟩ := G.condCoset_isGood (by decide) (by omega) hp_d c
      let pc := condCosetPMF cfg 3 c.val p_d hZp_pos
      let p_s := match S2.qs3 c with | p :: _ => p | [] => G.idealCosetPMF 3 (by decide) (by omega) c
      let S_d : FullSkel cfg := ⟨S_hi', S2.qs3, S2.qs2, S2.os1⟩
      let S_pop : FullSkel cfg := ⟨S_hi', Function.update S2.qs3 c (S2.qs3 c).tail, S2.qs2, S2.os1⟩
      have hps_good : G.IsGoodCosetDist 3 (by decide) (by omega) c (G.K 3) p_s := by
        dsimp only [p_s]; cases hq : S2.qs3 c with
        | nil => exact G.idealCosetPMF_isGood (by decide) (by omega) c hK3
        | cons p rest => exact (hS2.2.1 c).2 p (by rw [hq]; exact List.mem_cons_self)
      have hpZ_good : G.IsGoodLvlDist 2 G.K2_fc (combPMF pc p_s) := by
        have h := G.combPMF_isGood (by decide : 3 ≤ 3) (by omega) c hcond hps_good; rwa [← G.hK2fc_def] at h
      rw [tsum_condCoset_eq cfg 3 c.val p_d hZp_pos]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hbody : ∀ w, pc w * ∑' ar', fullArenaPMF S_d ar' * contDem w ar' =
          pc w * (if (S2.qs3 c).length = 0 then (1 : ℝ≥0∞) else 0) +
          pc w * ∑' wOld, p_s wOld * ∑' ar', fullArenaPMF S_pop ar' * Φ (fun j => (w j + wOld j) / 2) ar' := fun w => by
        by_cases hpw : pc w = 0
        · simp only [hpw, zero_mul, add_zero]
        · have hwc := (hcond.1 w hpw).2
          rw [← mul_add]; refine congrArg (pc w * ·) ?_
          have hpop := pop3_eval G S_d c (fun wOld ar' => Φ (fun j => (w j + wOld j) / 2) ar')
          dsimp only at hpop
          have hrew_w : ∀ ar', fullArenaPMF S_d ar' * contDem w ar' =
              fullArenaPMF S_d ar' * (if (S2.qs3 c).length = 0 then (1 : ℝ≥0∞) else 0) +
              fullArenaPMF S_d ar' * (match ar'.fifo 3 c.val with
                | wOld :: rest => Φ (fun j => (w j + wOld j) / 2) (ar'.setFifo 3 c.val rest)
                | [] => ∑' wOld, p_s wOld * Φ (fun j => (w j + wOld j) / 2) ar') := fun ar' => by
            by_cases har' : fullArenaPMF S_d ar' = 0
            · simp only [har', zero_mul, add_zero]
            · have hlen := (fullArenaPMF_low_props S_d ar' har').1 c
              dsimp only [S_d] at hlen; dsimp only [contDem]; rw [hwc, dite_eq_left c.isLt]
              cases hfi : ar'.fifo 3 c.val with
              | nil =>
                rw [hfi, List.length_nil] at hlen
                have hps_nil : p_s = G.idealCosetPMF 3 (by decide) (by omega) c := by
                  dsimp only [p_s]; rw [List.eq_nil_of_length_eq_zero hlen.symm]
                dsimp only; rw [ite_eq_left hlen.symm, mul_add, hps_nil]
              | cons _ _ =>
                rw [hfi, List.length_cons] at hlen
                dsimp only; rw [ite_eq_right (by omega : (S2.qs3 c).length ≠ 0), mul_zero, zero_add]
          rw [tsum_congr hrew_w, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; exact congrArg (_ + ·) hpop
      rw [tsum_congr hbody, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      have hcomb_eq : (∑' w, pc w * ∑' wOld, p_s wOld * ∑' ar', fullArenaPMF S_pop ar' * Φ (fun j => (w j + wOld j) / 2) ar') =
          ∑' z, combPMF pc p_s z * ∑' ar', fullArenaPMF S_pop ar' * Φ z ar' := by
        let gΦ := fun z => ∑' ar', fullArenaPMF S_pop ar' * Φ z ar'
        symm; unfold combPMF; classical
        trans (∑' z, ∑' w, pc w * ((∑' wOld, if z = fun j => (w j + wOld j) / 2 then p_s wOld else 0) * gΦ z))
        · exact tsum_congr fun z => by
            rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
            exact tsum_congr fun w => by rw [mul_assoc]; refine congrArg (pc w * ·) (congrArg (· * gΦ z) (by rw [PMF.map_apply]; exact tsum_congr fun _ => by convert rfl))
        rw [tsum_comm]; refine tsum_congr fun w => ?_
        trans (∑' z, ∑' wOld, pc w * ((if z = fun j => (w j + wOld j) / 2 then p_s wOld else 0) * gΦ z))
        · exact tsum_congr fun z => by rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        rw [tsum_comm, ← ENNReal.tsum_mul_left]; refine tsum_congr fun wOld => ?_
        rw [tsum_eq_single (fun j => (w j + wOld j) / 2) (fun z hz => by rw [ite_eq_right hz, zero_mul, mul_zero]), ite_eq_left rfl]
      rw [hcomb_eq]
      calc _ ≤ (if (S2.qs3 c).length = 0 then (1 : ℝ≥0∞) else 0) + (G.pot3 S_pop + cRem) :=
            add_le_add_right (hΦ S2 hS2 S_hi' hS_hi' c (combPMF pc p_s) hpZ_good) _
        _ = ((if (S2.qs3 c).length = 0 then (1 : ℝ≥0∞) else 0) + G.pot3 S_pop) + cRem := by rw [add_assoc]
        _ = ENNReal.ofReal (wFac * (∑ c', lam ^ (S2.qs3 c').length) + lam ^ (S2.qs3 c).length) + cRem := by rw [hpot_add ⟨S_hi', S2.qs3, S2.qs2, S2.os1⟩ c]
    calc (∑ c, _)
        ≤ ∑ c, ENNReal.ofReal (pd c) * (ENNReal.ofReal (wFac * (∑ c', lam ^ (S2.qs3 c').length) + lam ^ (S2.qs3 c).length) + cRem) :=
          Finset.sum_le_sum fun c _ => hper c
      _ = ENNReal.ofReal (∑ c, pd c * (wFac * (∑ c', lam ^ (S2.qs3 c').length) + lam ^ (S2.qs3 c).length)) + cRem := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_coset_pmfR_eq_one G.hValid (by decide : 1 ≤ 3) (by omega) p_d, one_mul]
          refine congrArg (· + cRem) ?_
          rw [show (∑ x, (pd x * (wFac * ∑ c', lam ^ (S2.qs3 c').length) + pd x * lam ^ (S2.qs3 x).length)) =
              ∑ x, pd x * (wFac * ∑ c', lam ^ (S2.qs3 c').length + lam ^ (S2.qs3 x).length) from
            Finset.sum_congr rfl fun _ _ => by ring]
          rw [ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg (hpd_nn c) (add_nonneg (mul_nonneg hwFac0.le (Finset.sum_nonneg fun _ _ => pow_nonneg hl0.le _)) (pow_nonneg hl0.le _))]
          exact Finset.sum_congr rfl fun c _ => (ENNReal.ofReal_mul (hpd_nn c)).symm
      _ ≤ ENNReal.ofReal (G2 (fun c => (S2.qs3 c).length) + lam ^ cfg.fifoCap) + cRem := by
          refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have hrew_sum : (∑ c, pd c * (wFac * (∑ c', lam ^ (S2.qs3 c').length) + lam ^ (S2.qs3 c).length)) =
              wFac * (∑ c', lam ^ (S2.qs3 c').length) + (∑ c, pd c * (lam ^ (S2.qs3 c).length - lam ^ cfg.fifoCap)) + lam ^ cfg.fifoCap := by
            have hpt : ∀ c, pd c * (wFac * (∑ c', lam ^ (S2.qs3 c').length) + lam ^ (S2.qs3 c).length) =
                (pd c * (wFac * (∑ c', lam ^ (S2.qs3 c').length)) + pd c * (lam ^ (S2.qs3 c).length - lam ^ cfg.fifoCap)) + pd c * lam ^ cfg.fifoCap := fun _ => by ring
            rw [Finset.sum_congr rfl fun c _ => hpt c, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hpd_sum1, one_mul, one_mul]
          rw [hrew_sum]
          have hle_sum : (∑ c, pd c * (lam ^ (S2.qs3 c).length - lam ^ cfg.fifoCap)) ≤
              ∑ c, (G.K 3 ^ 2 * pMin3 c) * (lam ^ (S2.qs3 c).length - lam ^ cfg.fifoCap) :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hpd_hi c) (sub_nonneg.mpr (pow_le_pow_of_le_one hl0.le hl1.le (hS2.2.1 c).1))
          have hG2_eq : G2 (fun c => (S2.qs3 c).length) =
              wFac * (∑ c, lam ^ (S2.qs3 c).length) + ∑ c, (G.K 3 ^ 2 * pMin3 c) * (lam ^ (S2.qs3 c).length - lam ^ cfg.fifoCap) := by
            dsimp only [G2, f3]; rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]; congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← mul_assoc, ← mul_assoc, hwf_inv, one_mul]
          linarith only [hle_sum, hG2_eq]
      _ = ENNReal.ofReal (G2 (fun c => (S2.qs3 c).length)) + cRem + ENNReal.ofReal (lam ^ cfg.fifoCap) := by
          rw [ENNReal.ofReal_add (hG2_nn _ fun c => (hS2.2.1 c).1) (pow_nonneg hl0.le _)]; ring
  have hstep_sup : ∀ (S0 : FullSkel cfg) (hS0 : G.fullSkelValid S0) (G_fun : (Fin (2 ^ (cfg.desc 3).a) → ℕ) → ℝ)
      (Ψ : TowerArenaState cfg.m → ℝ≥0∞) (B : ℝ) (cExt : ℝ≥0∞)
      (hΨ : ∀ S' : FullSkel cfg, G.fullSkelValid S' → (∑' ar', fullArenaPMF S' ar' * Ψ ar') ≤ ENNReal.ofReal (G_fun (fun c => (S'.qs3 c).length)) + cExt)
      (hG_nn : ∀ lens, (∀ c, lens c ≤ cfg.fifoCap) → 0 ≤ G_fun lens)
      (hstep : ∀ p : Fin (2 ^ (cfg.desc 3).a) → ℝ, (∀ c, pMin3 c ≤ p c ∧ p c ≤ 1) → (∑ c, p c = 1) →
        (∑ c, p c * G_fun (fun c' => if c' = c then min cfg.fifoCap ((S0.qs3 c).length + 1) else (S0.qs3 c').length)) ≤ B),
      (∑' ar0, fullArenaPMF S0 ar0 * ∑' s, G.idealSupplyOne 3 ar0 s * Ψ s.ar) ≤ ENNReal.ofReal B + cExt := fun S0 hS0 G_fun Ψ B cExt hΨ hG_nn hstep => by
    suffices h : (∑' ar0, fullArenaPMF S0 ar0 * ∑' s, G.idealSupplyOne 3 ar0 s * ((0 : ℝ≥0∞) * (s.badStore : ℝ≥0∞) + Ψ s.ar)) ≤
        (ENNReal.ofReal B + cExt) + (0 : ℝ≥0∞) * (G.hiBadUnit 4 + G.hiBadRem S0.hi 4 + ENNReal.ofReal (G.K 3 * G.babaiTail 3)) by
      simpa only [zero_mul, zero_add, add_zero] using h
    refine G.idealSupply3_full_eval 0 S0 hS0 Ψ (ENNReal.ofReal B + cExt) ?_
    intro S_hi' hS_hi' p_w hp_w; simp only [zero_mul, add_zero]
    let p := fun c : Fin (2 ^ (cfg.desc 3).a) => ∑' w, if towerCoset cfg 3 w = c.val then pmfR p_w w else 0
    have hp_lo : ∀ c, pMin3 c ≤ p c ∧ p c ≤ 1 := fun c => ⟨(G.coset_prob_bds_real 3 (by decide) (by omega) hp_w c).1, coset_real_le_one G.hValid (l := 3) (by decide) (by omega) p_w c⟩
    have hp_sum := sum_coset_real_eq_one G.hValid (l := 3) (by decide) (by omega) p_w
    calc (∑ c : Fin (2 ^ (cfg.desc 3).a), ENNReal.ofReal (p c) * _)
        ≤ ∑ c : Fin (2 ^ (cfg.desc 3).a), ENNReal.ofReal (p c) * (ENNReal.ofReal (G_fun (fun c' => if c' = c then min cfg.fifoCap ((S0.qs3 c).length + 1) else (S0.qs3 c').length)) + cExt) := by
          refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ zero_le
          have hSv := G.supply3_push_valid S0 hS0 S_hi' hS_hi' p_w hp_w c; dsimp only at hSv
          have hlen : (fun c' => ((if (S0.qs3 c).length < cfg.fifoCap then (⟨S_hi', Function.update S0.qs3 c (S0.qs3 c ++ [if h : 0 < ∑' w, if towerCoset cfg 3 w = c.val then pmfR p_w w else 0 then condCosetPMF cfg 3 c.val p_w h else G.idealCosetPMF 3 (by decide) (by omega) c]), S0.qs2, S0.os1⟩ : FullSkel cfg) else ⟨S_hi', S0.qs3, S0.qs2, S0.os1⟩).qs3 c').length) =
              fun c' => if c' = c then min cfg.fifoCap ((S0.qs3 c).length + 1) else (S0.qs3 c').length := by
            funext c'; have hcap := (hS0.2.1 c).1
            by_cases hlt : (S0.qs3 c).length < cfg.fifoCap
            · rw [ite_eq_left hlt]; dsimp only
              by_cases hc : c' = c
              · subst hc; rw [Function.update_self, List.length_append, List.length_singleton, ite_eq_left rfl, Nat.min_eq_right (by omega)]
              · rw [Function.update_of_ne hc, ite_eq_right hc]
            · rw [ite_eq_right hlt]; dsimp only
              by_cases hc : c' = c
              · subst hc; rw [ite_eq_left rfl, Nat.min_eq_left (by omega : cfg.fifoCap ≤ (S0.qs3 c').length + 1)]; exact le_antisymm hcap (Nat.le_of_not_lt hlt)
              · rw [ite_eq_right hc]
          have h := hΨ _ hSv; rwa [hlen] at h
      _ = ENNReal.ofReal (∑ c, p c * G_fun (fun c' => if c' = c then min cfg.fifoCap ((S0.qs3 c).length + 1) else (S0.qs3 c').length)) + cExt := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_coset_pmfR_eq_one G.hValid (by decide : 1 ≤ 3) (by omega) p_w, one_mul]
          congr 1; rw [ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg ((hpMin3_nn c).trans (hp_lo c).1) (hG_nn _ fun _ => by split_ifs <;> [exact Nat.min_le_left _ _; exact (hS0.2.1 _).1])]
          exact Finset.sum_congr rfl fun c _ => (ENNReal.ofReal_mul ((hpMin3_nn c).trans (hp_lo c).1)).symm
      _ ≤ ENNReal.ofReal B + cExt := add_le_add_left (ENNReal.ofReal_le_ofReal (hstep p hp_lo hp_sum)) _
  have h1 : ∀ S1 : FullSkel cfg, G.fullSkelValid S1 →
      (∑' ar1, fullArenaPMF S1 ar1 * contS1 ar1) ≤ ENNReal.ofReal (G1 (fun c => (S1.qs3 c).length)) + (cRem + ENNReal.ofReal (lam ^ cfg.fifoCap)) := fun S1 hS1 => by
    refine hstep_sup S1 hS1 G2 contS2 (G1 (fun c => (S1.qs3 c).length)) (cRem + ENNReal.ofReal (lam ^ cfg.fifoCap))
      (fun S' hS' => by rw [← add_assoc]; exact hdem S' hS') hG2_nn fun p hp hp1 => ?_
    dsimp only [G2, G1]
    have hmul : (∑ c, p c * (wFac * ∑ c', f3 c' (if c' = c then min cfg.fifoCap ((S1.qs3 c).length + 1) else (S1.qs3 c').length))) =
        wFac * ∑ c', ((1 - p c') * f3 c' (S1.qs3 c').length + p c' * f3 c' (min cfg.fifoCap ((S1.qs3 c').length + 1))) := by
      simp_rw [show ∀ c, p c * (wFac * ∑ c', f3 c' (if c' = c then min cfg.fifoCap ((S1.qs3 c).length + 1) else (S1.qs3 c').length)) =
        wFac * (p c * ∑ c', f3 c' (if c' = c then min cfg.fifoCap ((S1.qs3 c).length + 1) else (S1.qs3 c').length)) from fun _ => by ring,
        ← Finset.mul_sum]; exact congrArg (wFac * ·) (sum_push_avg (fun c => (S1.qs3 c).length) f3 p hp1)
    rw [hmul]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) hwFac0.le
    set x := (1 - lam) * pMin3 c
    have hcoeff : (1 / lam - 1) * (G.K 3 ^ 2 * pMin3 c) = 2 * x := by dsimp only [x, lam, lam3]; field_simp [(by linarith only [hR1] : G.K 3 ^ 2 ≠ 0)]
    have hfe : ∀ r, f3 c r = lam ^ cfg.fifoCap + (1 + 2 * x) * (lam ^ r - lam ^ cfg.fifoCap) := fun r => by dsimp only [f3]; rw [hcoeff]; ring
    rw [hfe, hfe, show (1 - p c) * (lam ^ cfg.fifoCap + (1 + 2 * x) * (lam ^ (S1.qs3 c).length - lam ^ cfg.fifoCap)) +
        p c * (lam ^ cfg.fifoCap + (1 + 2 * x) * (lam ^ min cfg.fifoCap ((S1.qs3 c).length + 1) - lam ^ cfg.fifoCap)) =
      lam ^ cfg.fifoCap + (1 + 2 * x) * ((1 - p c) * (lam ^ (S1.qs3 c).length - lam ^ cfg.fifoCap) +
        p c * (lam ^ min cfg.fifoCap ((S1.qs3 c).length + 1) - lam ^ cfg.fifoCap)) by ring]
    have hx0 : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hl1.le) (hpMin3_nn c)
    have hsg := mul_le_mul_of_nonneg_left (supply_g_step hl0 hl1 (hpMin3_nn c) (hp c).1 (hS1.2.1 c).1) (by linarith only [hx0] : 0 ≤ 1 + 2 * x)
    linarith only [hsg]
  refine (hstep_sup S hS G1 contS1 (wFac * ∑ c, lam ^ (S.qs3 c).length) (cRem + ENNReal.ofReal (lam ^ cfg.fifoCap)) h1 hG1_nn fun p hp hp1 => ?_).trans_eq ?_
  · let h1f : Fin (2 ^ (cfg.desc 3).a) → ℕ → ℝ := fun c r =>
      lam ^ cfg.fifoCap + (1 + 2 * ((1 - lam) * pMin3 c)) * (1 - (1 - lam) * pMin3 c) * (lam ^ r - lam ^ cfg.fifoCap)
    have hmul : (∑ c, p c * (wFac * ∑ c', h1f c' (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c').length))) =
        wFac * ∑ c', ((1 - p c') * h1f c' (S.qs3 c').length + p c' * h1f c' (min cfg.fifoCap ((S.qs3 c').length + 1))) := by
      simp_rw [show ∀ c, p c * (wFac * ∑ c', h1f c' (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c').length)) =
        wFac * (p c * ∑ c', h1f c' (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c').length)) from fun _ => by ring,
        ← Finset.mul_sum]; exact congrArg (wFac * ·) (sum_push_avg (fun c => (S.qs3 c).length) h1f p hp1)
    rw [hmul]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) hwFac0.le
    set x := (1 - lam) * pMin3 c
    have hx0 : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hl1.le) (hpMin3_nn c)
    have hx1 : x ≤ 1 := (mul_le_of_le_one_right (sub_nonneg.mpr hl1.le) (hpMin3_1 c)).trans (by linarith only [hl0])
    dsimp only [h1f]
    rw [show (1 - p c) * (lam ^ cfg.fifoCap + (1 + 2 * x) * (1 - x) * (lam ^ (S.qs3 c).length - lam ^ cfg.fifoCap)) +
        p c * (lam ^ cfg.fifoCap + (1 + 2 * x) * (1 - x) * (lam ^ min cfg.fifoCap ((S.qs3 c).length + 1) - lam ^ cfg.fifoCap)) =
      lam ^ cfg.fifoCap + (1 + 2 * x) * (1 - x) * ((1 - p c) * (lam ^ (S.qs3 c).length - lam ^ cfg.fifoCap) +
        p c * (lam ^ min cfg.fifoCap ((S.qs3 c).length + 1) - lam ^ cfg.fifoCap)) by ring]
    have hsg := mul_le_mul_of_nonneg_left (supply_g_step hl0 hl1 (hpMin3_nn c) (hp c).1 (hS.2.1 c).1) (mul_nonneg (by linarith only [hx0] : 0 ≤ 1 + 2 * x) (sub_nonneg.mpr hx1))
    have hge := sub_nonneg.mpr (pow_le_pow_of_le_one hl0.le hl1.le (hS.2.1 c).1)
    have hpoly : (1 + 2 * x) * (1 - x) * (1 - x) ≤ 1 := by
      have hid : 1 - (1 + 2 * x) * (1 - x) * (1 - x) = x ^ 2 * (3 - 2 * x) := by ring
      linarith only [hid, mul_nonneg (sq_nonneg x) (by linarith only [hx1] : 0 ≤ 3 - 2 * x)]
    have h4 : (1 + 2 * x) * (1 - x) * ((1 - x) * (lam ^ (S.qs3 c).length - lam ^ cfg.fifoCap)) ≤ lam ^ (S.qs3 c).length - lam ^ cfg.fifoCap := by
      calc _ = ((1 + 2 * x) * (1 - x) * (1 - x)) * (lam ^ (S.qs3 c).length - lam ^ cfg.fifoCap) := by ring
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hpoly hge
        _ = _ := one_mul _
    linarith only [hsg, h4]
  · unfold pot3; rw [add_assoc]

/-- Lifting `idealSample3_pot3_cont` through `idealSupplyOne 2`. -/
private theorem idealSupply2_pot3_cont (S : FullSkel cfg) (hS : G.fullSkelValid S)
    (Φ : TowerArenaState cfg.m → ℝ≥0∞) (cRem : ℝ≥0∞)
    (hΦ : ∀ S' : FullSkel cfg, G.fullSkelValid S' → (∑' ar', fullArenaPMF S' ar' * Φ ar') ≤ G.pot3 S' + cRem) :
    (∑' ar, fullArenaPMF S ar * ∑' r, G.idealSupplyOne 2 ar r * ((r.uf3 : ℝ≥0∞) + Φ r.ar)) ≤
      G.pot3 S + cRem + ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := by
  have hLf4 := G.hValid.hLf4
  let ψ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun z ar =>
    let c := towerCoset cfg 2 z
    if (ar.fifo 2 c).length < cfg.fifoCap then Φ (ar.setFifo 2 c (ar.fifo 2 c ++ [z])) else Φ ar
  have hrew : ∀ ar, (∑' r, G.idealSupplyOne 2 ar r * ((r.uf3 : ℝ≥0∞) + Φ r.ar)) =
      ∑' r1, G.idealSample 3 ar r1 * ((r1.uf3 : ℝ≥0∞) + ψ r1.w r1.ar) := fun ar => by
    unfold idealSupplyOne; classical
    trans (∑' r, ∑' r1, G.idealSample 3 ar r1 * ((if r = (if (r1.ar.fifo 2 (towerCoset cfg 2 r1.w)).length < cfg.fifoCap then
      ⟨r1.w, r1.ar.setFifo 2 (towerCoset cfg 2 r1.w) (r1.ar.fifo 2 (towerCoset cfg 2 r1.w) ++ [r1.w]),
       r1.uf3, r1.uf2, r1.badStore + (if towerStoreCheck cfg 2 r1.w then 0 else 1), r1.nCalls⟩ else r1) then (1 : ℝ≥0∞) else 0) * ((r.uf3 : ℝ≥0∞) + Φ r.ar)))
    · exact tsum_congr fun r => by
        rw [PMF.map_apply, ← ENNReal.tsum_mul_right]; refine tsum_congr fun r1 => ?_; dsimp only
        by_cases h : r = (if (r1.ar.fifo 2 (towerCoset cfg 2 r1.w)).length < cfg.fifoCap then
          ⟨r1.w, r1.ar.setFifo 2 (towerCoset cfg 2 r1.w) (r1.ar.fifo 2 (towerCoset cfg 2 r1.w) ++ [r1.w]),
           r1.uf3, r1.uf2, r1.badStore + (if towerStoreCheck cfg 2 r1.w then 0 else 1), r1.nCalls⟩ else r1)
        · rw [ite_eq_left h, ite_eq_left h, one_mul]
        · rw [ite_eq_right h, ite_eq_right h, zero_mul, mul_zero]
    rw [tsum_comm]; refine tsum_congr fun r1 => ?_
    rw [tsum_eq_single _ (fun r hr => by rw [ite_eq_right hr, zero_mul, mul_zero]), ite_eq_left rfl, one_mul]
    dsimp only [ψ]; by_cases hlt : (r1.ar.fifo 2 (towerCoset cfg 2 r1.w)).length < cfg.fifoCap
    · rw [ite_eq_left hlt, ite_eq_left hlt]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hrew ar)]
  refine G.idealSample3_pot3_cont S hS ψ cRem ?_
  intro S2 hS2 S_hi' hS_hi' c3 p_Z hpZ
  let S_pop : FullSkel cfg := ⟨S_hi', Function.update S2.qs3 c3 (S2.qs3 c3).tail, S2.qs2, S2.os1⟩
  have hSpop_v := G.pop3_valid S2 hS2 S_hi' hS_hi' c3
  have hpart : (∑' z, p_Z z * ∑' ar', fullArenaPMF S_pop ar' * ψ z ar') =
      ∑ c2 : Fin (2 ^ (cfg.desc 2).a), ∑' z, (if towerCoset cfg 2 z = c2.val then p_Z z else 0) * ∑' ar', fullArenaPMF S_pop ar' * ψ z ar' := by
    rw [← ennreal_tsum_sum]; refine tsum_congr fun z => ?_
    have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z
    rw [Finset.sum_eq_single ⟨towerCoset cfg 2 z, hc_lt⟩
      (fun c2 _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm)), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  change (∑' z, p_Z z * ∑' ar', fullArenaPMF S_pop ar' * ψ z ar') ≤ _
  rw [hpart]
  calc (∑ c2, _)
      ≤ ∑ c2 : Fin (2 ^ (cfg.desc 2).a), ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c2.val then pmfR p_Z z else 0) * (G.pot3 S_pop + cRem) := by
        refine Finset.sum_le_sum fun c2 _ => ?_
        obtain ⟨hZp_pos, hcond⟩ := G.condCoset_isGood (by decide) (by omega) hpZ c2
        rw [tsum_condCoset_eq cfg 2 c2.val p_Z hZp_pos]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        let pc2 := condCosetPMF cfg 2 c2.val p_Z hZp_pos
        have hstep : (∑' z, pc2 z * ∑' ar', fullArenaPMF S_pop ar' * ψ z ar') =
            ∑' ar', fullArenaPMF (if (S_pop.qs2 c2).length < cfg.fifoCap then ⟨S_pop.hi, S_pop.qs3, Function.update S_pop.qs2 c2 (S_pop.qs2 c2 ++ [pc2]), S_pop.os1⟩ else S_pop) ar' * Φ ar' := by
          rw [← push2_eval S_pop c2 pc2 Φ]; refine tsum_congr fun z => ?_
          by_cases hz : pc2 z = 0
          · simp only [hz, zero_mul]
          · refine congrArg (pc2 z * ·) (tsum_congr fun ar' => ?_); dsimp only [ψ]; rw [(hcond.1 z hz).2]
        rw [hstep]
        have hSv := G.supply2_push_valid S_pop hSpop_v p_Z hpZ c2; dsimp only at hSv; rw [dite_eq_left hZp_pos] at hSv
        have h := hΦ _ hSv
        have hp3_eq : G.pot3 (if (S_pop.qs2 c2).length < cfg.fifoCap then ⟨S_pop.hi, S_pop.qs3, Function.update S_pop.qs2 c2 (S_pop.qs2 c2 ++ [pc2]), S_pop.os1⟩ else S_pop) = G.pot3 S_pop := by
          by_cases hlt : (S_pop.qs2 c2).length < cfg.fifoCap <;> simp only [hlt, ↓reduceIte, pot3]
        rwa [hp3_eq] at h
    _ = G.pot3 S_pop + cRem := by rw [← Finset.sum_mul, sum_coset_pmfR_eq_one G.hValid (by decide : 1 ≤ 2) (by omega) p_Z, one_mul]

/-- Lifting `idealSample3_pot3_cont` through `idealSample 2` (`3 * lam3^C`, with `lvlMem 2` support). -/
private theorem idealSample2_pot3_cont (S : FullSkel cfg) (hS : G.fullSkelValid S)
    (Φ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞) (cRem : ℝ≥0∞)
    (hΦ : ∀ (S2 : FullSkel cfg), G.fullSkelValid S2 →
      ∀ (c2 : Fin (2 ^ (cfg.desc 2).a)) (p_W : PMF (Fin cfg.m → ℤ)),
        (∀ w, p_W w ≠ 0 → cfg.lvlMem 2 w) →
        let S_pop : FullSkel cfg := ⟨S2.hi, S2.qs3, Function.update S2.qs2 c2 (S2.qs2 c2).tail, S2.os1⟩
        (∑' w, p_W w * ∑' ar', fullArenaPMF S_pop ar' * Φ w ar') ≤ G.pot3 S_pop + cRem) :
    (∑' ar, fullArenaPMF S ar * ∑' r, G.idealSample 2 ar r * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar)) ≤
      G.pot3 S + cRem + 3 * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := by
  have hLf4 := G.hValid.hLf4
  let contDem : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun z ar =>
    let c := towerCoset cfg 2 z
    if hc : c < 2 ^ (cfg.desc 2).a then
      match ar.fifo 2 c with
      | wOld :: rest => Φ (fun j => (z j + wOld j) / 2) (ar.setFifo 2 c rest)
      | [] => ∑' wOld, G.idealCosetPMF 2 (by decide) (by omega) ⟨c, hc⟩ wOld * Φ (fun j => (z j + wOld j) / 2) ar
    else 0
  let contS2 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar2 => ∑' dem, G.idealSample 3 ar2 dem * ((dem.uf3 : ℝ≥0∞) + contDem dem.w dem.ar)
  let contS1 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar1 => ∑' s2, G.idealSupplyOne 2 ar1 s2 * ((s2.uf3 : ℝ≥0∞) + contS2 s2.ar)
  have hfold : ∀ ar, (∑' r, G.idealSample 2 ar r * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar)) =
      ∑' s1, G.idealSupplyOne 2 ar s1 * ((s1.uf3 : ℝ≥0∞) + contS1 s1.ar) := fun ar => by
    have hdef : G.idealSample 2 ar =
        (G.idealSupplyOne 2 ar).bind fun s1 =>
          (G.idealSupplyOne 2 s1.ar).bind fun s2 =>
            (G.idealSample 3 s2.ar).bind fun dem =>
              let c := towerCoset cfg 2 dem.w
              match dem.ar.fifo 2 c with
              | wOld :: rest => PMF.pure (⟨fun j => (dem.w j + wOld j) / 2, dem.ar.setFifo 2 c rest,
                  s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2,
                  s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
              | [] => if hc : c < 2 ^ (cfg.desc 2).a then
                  (G.idealCosetPMF 2 (by decide) (by omega) ⟨c, hc⟩).map fun (wOld : Fin cfg.m → ℤ) =>
                    (⟨fun j => (dem.w j + wOld j) / 2, dem.ar,
                     s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2 + 1,
                     s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
                else PMF.pure (⟨0, dem.ar, s1.uf3 + s2.uf3 + dem.uf3 + 1, s1.uf2 + s2.uf2 + dem.uf2 + 1,
                  s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m) := by
      conv_lhs => unfold idealSample
      rw [dite_eq_right (by omega : ¬cfg.L_f < 2), dite_eq_right (by decide : ¬(4 ≤ 2))]
      exact congrArg (PMF.bind (G.idealSupplyOne 2 ar)) (funext fun s1 =>
        congrArg (PMF.bind (G.idealSupplyOne 2 s1.ar)) (funext fun s2 =>
          congrArg (PMF.bind (G.idealSample 3 s2.ar)) (funext fun dem => by
            dsimp only
            cases dem.ar.fifo 2 (towerCoset cfg 2 dem.w) with
            | cons _ _ => rfl
            | nil =>
              dsimp only
              by_cases hc : towerCoset cfg 2 dem.w < 2 ^ (cfg.desc 2).a
              · simp only [hc, show 1 ≤ 2 by decide, and_self, ↓reduceDIte, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, Nat.add_zero]
              · simp only [hc, and_false, ↓reduceDIte])))
    rw [hdef]; classical
    let d2 := fun (s1 s2 dem : IdealRes cfg.m) =>
      let c := towerCoset cfg 2 dem.w
      match dem.ar.fifo 2 c with
      | wOld :: rest => PMF.pure (⟨fun j => (dem.w j + wOld j) / 2, dem.ar.setFifo 2 c rest,
          s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2,
          s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
      | [] => if hc : c < 2 ^ (cfg.desc 2).a then
          (G.idealCosetPMF 2 (by decide) (by omega) ⟨c, hc⟩).map fun (wOld : Fin cfg.m → ℤ) =>
            (⟨fun j => (dem.w j + wOld j) / 2, dem.ar,
             s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2 + 1,
             s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
        else PMF.pure (⟨0, dem.ar, s1.uf3 + s2.uf3 + dem.uf3 + 1, s1.uf2 + s2.uf2 + dem.uf2 + 1,
          s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
    trans (∑' r : IdealRes cfg.m, ∑' s1 : IdealRes cfg.m, G.idealSupplyOne 2 ar s1 * (((G.idealSupplyOne 2 s1.ar).bind fun s2 => (G.idealSample 3 s2.ar).bind (d2 s1 s2)) r * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar)))
    · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s1 => mul_assoc _ _ _
    rw [tsum_comm]; refine tsum_congr fun s1 => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 2 ar s1 * ·) ?_
    trans (∑' s2, G.idealSupplyOne 2 s1.ar s2 * ((s1.uf3 : ℝ≥0∞) + (s2.uf3 : ℝ≥0∞) + contS2 s2.ar))
    · trans (∑' r : IdealRes cfg.m, ∑' s2 : IdealRes cfg.m, G.idealSupplyOne 2 s1.ar s2 * (((G.idealSample 3 s2.ar).bind (d2 s1 s2)) r * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar)))
      · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s2 => mul_assoc _ _ _
      rw [tsum_comm]; refine tsum_congr fun s2 => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 2 s1.ar s2 * ·) ?_
      trans (∑' dem, G.idealSample 3 s2.ar dem * ((s1.uf3 : ℝ≥0∞) + (s2.uf3 : ℝ≥0∞) + (dem.uf3 : ℝ≥0∞) + contDem dem.w dem.ar))
      · trans (∑' r : IdealRes cfg.m, ∑' dem : IdealRes cfg.m, G.idealSample 3 s2.ar dem * (d2 s1 s2 dem r * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar)))
        · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun dem => mul_assoc _ _ _
        rw [tsum_comm]; refine tsum_congr fun dem => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSample 3 s2.ar dem * ·) ?_
        have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) dem.w
        dsimp only [d2, contDem]
        cases hq : dem.ar.fifo 2 (towerCoset cfg 2 dem.w) with
        | cons wOld rest =>
          simp only [hc_lt, ↓reduceDIte]
          rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul]
          dsimp only; simp only [Nat.cast_add, add_assoc]
        | nil =>
          rw [dite_eq_left hc_lt, dite_eq_left hc_lt]
          let mkR2 : (Fin cfg.m → ℤ) → IdealRes cfg.m := fun wOld =>
            ⟨fun j => (dem.w j + wOld j) / 2, dem.ar, s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2 + 1,
             s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩
          trans (∑' r : IdealRes cfg.m, ∑' wOld : Fin cfg.m → ℤ, (if r = mkR2 wOld then G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld else 0) * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar))
          · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          have hin : ∀ wOld : Fin cfg.m → ℤ, (∑' r : IdealRes cfg.m, (if r = mkR2 wOld then G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld else 0) * ((r.uf3 : ℝ≥0∞) + Φ r.w r.ar)) =
              G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld * ((s1.uf3 : ℝ≥0∞) + (s2.uf3 : ℝ≥0∞) + (dem.uf3 : ℝ≥0∞)) +
              G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld * Φ (fun j => (dem.w j + wOld j) / 2) dem.ar := fun wOld => by
            rw [tsum_eq_single (mkR2 wOld) (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]
            dsimp only [mkR2]; simp only [Nat.cast_add, mul_add, add_assoc]
          rw [tsum_congr hin, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · rw [tsum_congr fun dem => show _ = G.idealSample 3 s2.ar dem * ((s1.uf3 : ℝ≥0∞) + (s2.uf3 : ℝ≥0∞)) + G.idealSample 3 s2.ar dem * ((dem.uf3 : ℝ≥0∞) + contDem dem.w dem.ar) by ring,
            tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, add_assoc]
    · rw [tsum_congr fun s2 => show _ = G.idealSupplyOne 2 s1.ar s2 * (s1.uf3 : ℝ≥0∞) + G.idealSupplyOne 2 s1.ar s2 * ((s2.uf3 : ℝ≥0∞) + contS2 s2.ar) by ring,
          tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hfold ar)]
  have h_mid_lvl2 : ∀ (c2 : Fin (2 ^ (cfg.desc 2).a)) (z wOld : Fin cfg.m → ℤ),
      cfg.lvlMem 3 z → towerCoset cfg 2 z = c2.val →
      cfg.lvlMem 3 wOld → towerCoset cfg 2 wOld = c2.val →
      cfg.lvlMem 2 (fun j => (z j + wOld j) / 2) := fun c2 z wOld hz hzc hw hwc => by
    obtain ⟨u, hu, _⟩ := G.hcos_rep 2 (by decide) (by omega) c2 z hz hzc
    obtain ⟨v, hv, _⟩ := G.hcos_rep 2 (by decide) (by omega) c2 wOld hw hwc
    have heq : (fun j => (z j + wOld j) / 2) = fun j => G.rep 2 (by decide) (by omega) c2 j + (u.val j + v.val j) :=
      funext fun j => by rw [hu j, hv j]; omega
    rw [heq]
    exact G.hLvlAdd 1 (by omega) _ _ (G.hLvlMono 2 (by decide) (by omega) _ (G.hrep_mem 2 (by decide) (by omega) c2))
      (G.hLvlAdd 1 (by omega) _ _ u.property v.property)
  have hdem : ∀ S2 : FullSkel cfg, G.fullSkelValid S2 → (∑' ar2, fullArenaPMF S2 ar2 * contS2 ar2) ≤ G.pot3 S2 + cRem + ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := fun S2 hS2 => by
    refine G.idealSample3_pot3_cont S2 hS2 contDem cRem ?_
    intro S2' hS2' S_hi' hS_hi' c3 p_Z hpZ
    let S_pop3 : FullSkel cfg := ⟨S_hi', Function.update S2'.qs3 c3 (S2'.qs3 c3).tail, S2'.qs2, S2'.os1⟩
    have hSpop3_v := G.pop3_valid S2' hS2' S_hi' hS_hi' c3
    have hpart2 : (∑' z, p_Z z * ∑' ar', fullArenaPMF S_pop3 ar' * contDem z ar') =
        ∑ c2 : Fin (2 ^ (cfg.desc 2).a), ∑' z, (if towerCoset cfg 2 z = c2.val then p_Z z else 0) * ∑' ar', fullArenaPMF S_pop3 ar' * contDem z ar' := by
      rw [← ennreal_tsum_sum]; refine tsum_congr fun z => ?_
      have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z
      rw [Finset.sum_eq_single ⟨towerCoset cfg 2 z, hc_lt⟩
        (fun c2 _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm)), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    change (∑' z, p_Z z * ∑' ar', fullArenaPMF S_pop3 ar' * contDem z ar') ≤ _
    rw [hpart2]
    calc (∑ c2, _)
        ≤ ∑ c2 : Fin (2 ^ (cfg.desc 2).a), (∑' z, if towerCoset cfg 2 z = c2.val then p_Z z else 0) * (G.pot3 S_pop3 + cRem) := by
          refine Finset.sum_le_sum fun c2 _ => ?_
          by_cases hZp0 : (∑' z, if towerCoset cfg 2 z = c2.val then p_Z z else 0) = 0
          · have h0 : ∀ z, (if towerCoset cfg 2 z = c2.val then p_Z z else 0) = 0 := fun z =>
              (ENNReal.tsum_eq_zero.mp hZp0) z
            simp only [h0, zero_mul, tsum_zero, le_refl]
          · have hZp_pos : 0 < ∑' z, if towerCoset cfg 2 z = c2.val then pmfR p_Z z else 0 := by
              by_contra hle; push Not at hle
              apply hZp0; rw [ENNReal.tsum_eq_zero]; intro z
              by_cases hz : towerCoset cfg 2 z = c2.val
              · rw [ite_eq_left hz]
                have hrz : pmfR p_Z z = 0 := by
                  have hsum_r : Summable (fun z => if towerCoset cfg 2 z = c2.val then pmfR p_Z z else 0) :=
                    (pmfR_summable p_Z).of_nonneg_of_le (fun _ => by split_ifs <;> [exact pmfR_nonneg p_Z _; exact le_rfl]) (fun _ => by split_ifs <;> [exact le_rfl; exact pmfR_nonneg p_Z _])
                  have := (hsum_r.le_tsum z fun _ _ => by split_ifs <;> [exact pmfR_nonneg p_Z _; exact le_rfl]).trans hle
                  rw [ite_eq_left hz] at this; exact le_antisymm this (pmfR_nonneg p_Z z)
                rw [← pmfR_ofReal p_Z z, hrz, ENNReal.ofReal_zero]
              · rw [ite_eq_right hz]
            have hz_eq : ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c2.val then pmfR p_Z z else 0) = ∑' z, if towerCoset cfg 2 z = c2.val then p_Z z else 0 := by
              have hsum_r : Summable (fun z => if towerCoset cfg 2 z = c2.val then pmfR p_Z z else 0) :=
                (pmfR_summable p_Z).of_nonneg_of_le (fun _ => by split_ifs <;> [exact pmfR_nonneg p_Z _; exact le_rfl]) (fun _ => by split_ifs <;> [exact le_rfl; exact pmfR_nonneg p_Z _])
              rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by split_ifs <;> [exact pmfR_nonneg p_Z _; exact le_rfl]) hsum_r]
              exact tsum_congr fun _ => by split_ifs <;> [exact pmfR_ofReal p_Z _; exact ENNReal.ofReal_zero]
            rw [← hz_eq, tsum_condCoset_eq cfg 2 c2.val p_Z hZp_pos]
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            let pc2 := condCosetPMF cfg 2 c2.val p_Z hZp_pos
            let p_s2 := match S_pop3.qs2 c2 with | p :: _ => p | [] => G.idealCosetPMF 2 (by decide) (by omega) c2
            let S_pop2 : FullSkel cfg := ⟨S_pop3.hi, S_pop3.qs3, Function.update S_pop3.qs2 c2 (S_pop3.qs2 c2).tail, S_pop3.os1⟩
            have hbody : ∀ z, pc2 z * ∑' ar', fullArenaPMF S_pop3 ar' * contDem z ar' =
                pc2 z * ∑' wOld, p_s2 wOld * ∑' ar', fullArenaPMF S_pop2 ar' * Φ (fun j => (z j + wOld j) / 2) ar' := fun z => by
              by_cases hz : pc2 z = 0
              · simp only [hz, zero_mul]
              · have hzc : towerCoset cfg 2 z = c2.val := by
                  by_contra hne; apply hz
                  change ENNReal.ofReal ((if towerCoset cfg 2 z = c2.val then pmfR p_Z z else 0) / _) = 0
                  rw [ite_eq_right hne, zero_div, ENNReal.ofReal_zero]
                refine congrArg (pc2 z * ·) ?_
                have hpop := pop2_eval G S_pop3 c2 (fun wOld ar' => Φ (fun j => (z j + wOld j) / 2) ar')
                dsimp only at hpop; refine (tsum_congr fun ar' => ?_).trans hpop
                dsimp only [contDem]; rw [hzc, dite_eq_left c2.isLt]
                cases hfi : ar'.fifo 2 c2.val with
                | cons _ _ => rfl
                | nil =>
                  by_cases har' : fullArenaPMF S_pop3 ar' = 0
                  · simp only [har', zero_mul]
                  · have hlen := (fullArenaPMF_low_props S_pop3 ar' har').2.1 c2
                    rw [hfi, List.length_nil] at hlen
                    dsimp only; rw [List.eq_nil_of_length_eq_zero hlen.symm]
            rw [tsum_congr hbody]
            have hcomb_eq : (∑' z, pc2 z * ∑' wOld, p_s2 wOld * ∑' ar', fullArenaPMF S_pop2 ar' * Φ (fun j => (z j + wOld j) / 2) ar') =
                ∑' w, combPMF pc2 p_s2 w * ∑' ar', fullArenaPMF S_pop2 ar' * Φ w ar' := by
              let gΦ := fun w => ∑' ar', fullArenaPMF S_pop2 ar' * Φ w ar'
              symm; unfold combPMF; classical
              trans (∑' w, ∑' z, pc2 z * ((∑' wOld, if w = fun j => (z j + wOld j) / 2 then p_s2 wOld else 0) * gΦ w))
              · exact tsum_congr fun w => by
                  rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
                  exact tsum_congr fun z => by
                    rw [mul_assoc]; refine congrArg (pc2 z * ·) (congrArg (· * gΦ w) (by rw [PMF.map_apply]; exact tsum_congr fun _ => by convert rfl))
              rw [tsum_comm]; refine tsum_congr fun z => ?_
              trans (∑' w, ∑' wOld, pc2 z * ((if w = fun j => (z j + wOld j) / 2 then p_s2 wOld else 0) * gΦ w))
              · exact tsum_congr fun w => by rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
              rw [tsum_comm, ← ENNReal.tsum_mul_left]; refine tsum_congr fun wOld => ?_
              rw [tsum_eq_single (fun j => (z j + wOld j) / 2) (fun w hw => by rw [ite_eq_right hw, zero_mul, mul_zero]), ite_eq_left rfl]
            have hpW_supp : ∀ w, combPMF pc2 p_s2 w ≠ 0 → cfg.lvlMem 2 w := fun w hw => by
              unfold combPMF at hw; rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hw
              rcases hw with ⟨z, hz, hw⟩; rw [PMF.mem_support_map_iff] at hw; rcases hw with ⟨wOld, hwOld, rfl⟩
              have hzm : cfg.lvlMem 3 z ∧ towerCoset cfg 2 z = c2.val :=
                (G.condCoset_isGood (by decide) (by omega) hpZ c2).2.1 z ((PMF.mem_support_iff _ _).mp hz)
              have hps2_g : G.IsGoodCosetDist 2 (by decide) (by omega) c2 G.K2_fc p_s2 := by
                dsimp only [p_s2]; cases hq : S_pop3.qs2 c2 with
                | nil => exact G.idealCosetPMF_isGood (by decide) (by omega) c2 G.K2fc_ge1
                | cons p rest => exact (hSpop3_v.2.2.1 c2).2 p (by rw [hq]; exact List.mem_cons_self)
              have hwm := hps2_g.1 wOld ((PMF.mem_support_iff _ _).mp hwOld)
              exact h_mid_lvl2 c2 z wOld hzm.1 hzm.2 hwm.1 hwm.2
            rw [hcomb_eq]; exact hΦ S_pop3 hSpop3_v c2 (combPMF pc2 p_s2) hpW_supp
      _ = G.pot3 S_pop3 + cRem := by
          rw [← Finset.sum_mul, ← ennreal_tsum_sum]
          have h1 : (∑' z, ∑ c2 : Fin (2 ^ (cfg.desc 2).a), if towerCoset cfg 2 z = c2.val then p_Z z else 0) = 1 := by
            calc _ = ∑' z, p_Z z := tsum_congr fun z => by
                  have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z
                  rw [Finset.sum_eq_single ⟨towerCoset cfg 2 z, hc_lt⟩
                    (fun c2 _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm))])
                    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
              _ = 1 := p_Z.tsum_coe
          rw [h1, one_mul]
  have h1 : ∀ S1 : FullSkel cfg, G.fullSkelValid S1 → (∑' ar1, fullArenaPMF S1 ar1 * contS1 ar1) ≤ G.pot3 S1 + cRem + 2 * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := fun S1 hS1 => by
    have h := G.idealSupply2_pot3_cont S1 hS1 contS2 (cRem + ENNReal.ofReal (G.lam3 ^ cfg.fifoCap)) fun S' hS' => by
      rw [← add_assoc]; exact hdem S' hS'
    calc _ ≤ G.pot3 S1 + (cRem + ENNReal.ofReal (G.lam3 ^ cfg.fifoCap)) + ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := h
      _ = _ := by ring
  have h0 := G.idealSupply2_pot3_cont S hS contS1 (cRem + 2 * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap)) fun S' hS' => by
    rw [← add_assoc]; exact h1 S' hS'
  calc _ ≤ G.pot3 S + (cRem + 2 * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap)) + ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := h0
    _ = _ := by ring

/-- Master Level-3 FIFO underflow bound: `E[r.uf3] ≤ ENNReal.ofReal G.uf3Bound`. -/
theorem idealTowerRun_uf3_le :
    (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * (r.uf3 : ℝ≥0∞)) ≤
      ENNReal.ofReal G.uf3Bound := by
  have hLf4 := G.hValid.hLf4; have hK3 := G.K3_ge1; have hK3p := G.K3_pos
  have ⟨hl0, hl1⟩ := G.lam3_bds
  have hR1 : 1 ≤ G.K 3 ^ 2 := one_le_pow₀ hK3
  have hwFac0 : 0 < G.lam3 / (1 - G.lam3) := div_pos hl0 (sub_pos.mpr hl1)
  have huf3_sup3 : ∀ ar s, G.idealSupplyOne 3 ar s ≠ 0 → s.uf3 = 0 := fun ar s hs => by
    unfold idealSupplyOne at hs; rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hs
    rcases hs with ⟨r, hr, rfl⟩
    have h0 : ∀ (lvl : ℕ) (hl4 : 4 ≤ lvl) (ar : TowerArenaState cfg.m) (r : IdealRes cfg.m), G.idealSample lvl ar r ≠ 0 → r.uf3 = 0 := by
      intro lvl hl4 ar
      induction hpair : (cfg.L_f + 1 - lvl, 2 ^ (cfg.desc lvl).a - ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a))
        using WellFounded.induction (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf) generalizing lvl ar with
      | h p ih =>
        intro r hr; unfold idealSample at hr
        by_cases htop : cfg.L_f < lvl
        · simp only [htop, ↓reduceDIte] at hr; rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hr; rcases hr with ⟨_, _, rfl⟩; rfl
        · simp only [htop, hl4, ↓reduceDIte] at hr; rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hr; rcases hr with ⟨r1, hr1, hr2⟩
          have h1 := ih _ (by rw [← hpair]; exact Prod.Lex.left _ _ (show cfg.L_f + 1 - (lvl + 1) < cfg.L_f + 1 - lvl by omega)) (lvl + 1) (by omega) ar rfl r1 ((PMF.mem_support_iff _ _).mp hr1)
          cases hos : r1.ar.oneSlot lvl (towerCoset cfg lvl r1.w) with
          | some _ => rw [hos] at hr2; rw [PMF.mem_support_pure_iff] at hr2; subst hr2; exact h1
          | none =>
            rw [hos] at hr2; dsimp only at hr2
            by_cases hdec : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a)
            · rw [dite_eq_left hdec, PMF.mem_support_map_iff] at hr2; rcases hr2 with ⟨r2, hr2', rfl⟩
              have hle := oneSlotOcc_le (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)) lvl (2 ^ (cfg.desc lvl).a)
              have h2 := ih _ (by rw [← hpair]; exact Prod.Lex.right _ (show 2 ^ (cfg.desc lvl).a - (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < 2 ^ (cfg.desc lvl).a - ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) by omega)) lvl hl4 _ rfl r2 ((PMF.mem_support_iff _ _).mp hr2')
              dsimp only; rw [h1, h2]
            · rw [dite_eq_right hdec, PMF.mem_support_pure_iff] at hr2; subst hr2; exact h1
    have h := h0 4 le_rfl ar r ((PMF.mem_support_iff _ _).mp hr)
    by_cases hlt : (r.ar.fifo 3 (towerCoset cfg 3 r.w)).length < cfg.fifoCap
    · dsimp only; rw [ite_eq_left hlt]; exact h
    · dsimp only; rw [ite_eq_right hlt]; exact h
  have huf3_w3 : ∀ t ar r, G.idealWarmup 3 t ar r ≠ 0 → r.uf3 = 0 := by
    intro t; induction t with
    | zero => intro ar r hr; unfold idealWarmup at hr; rw [← PMF.mem_support_iff, PMF.mem_support_pure_iff] at hr; subst hr; rfl
    | succ t ih =>
      intro ar r hr; unfold idealWarmup at hr; rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hr
      rcases hr with ⟨r1, hr1, hr2⟩; rw [PMF.mem_support_map_iff] at hr2; rcases hr2 with ⟨r2, hr2, rfl⟩
      dsimp only; rw [huf3_sup3 ar r1 ((PMF.mem_support_iff _ _).mp hr1), ih r1.ar r2 ((PMF.mem_support_iff _ _).mp hr2)]
  -- Step A: `idealLvl1Loop n`
  have hl1 : ∀ n (S : FullSkel cfg), G.fullSkelValid S →
      (∑' ar, fullArenaPMF S ar * ∑' r, G.idealLvl1Loop n ar r * (r.uf3 : ℝ≥0∞)) ≤
        G.pot3 S + (n : ℝ≥0∞) * (3 * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap)) := by
    intro n; induction n with
    | zero =>
      intro S _
      have hrew : ∀ ar, (∑' r, G.idealLvl1Loop 0 ar r * (r.uf3 : ℝ≥0∞)) = 0 := fun ar => by
        unfold idealLvl1Loop; rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul]; simp only [Nat.cast_zero]
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hrew ar)]
      simp only [mul_zero, tsum_zero, zero_le]
    | succ n ih =>
      intro S hS
      let Φ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun w ar1 =>
        let c := towerCoset cfg 1 w
        match ar1.oneSlot 1 c with
        | none => ∑' r2, G.idealLvl1Loop n (ar1.setOneSlot 1 c (some w)) r2 * (r2.uf3 : ℝ≥0∞)
        | some wOld =>
          if isShort (fun j => (w j + wOld j) / 2) then 0
          else ∑' r2, G.idealLvl1Loop n (ar1.setOneSlot 1 c none) r2 * (r2.uf3 : ℝ≥0∞)
      have hfold : ∀ ar, (∑' r, G.idealLvl1Loop (n + 1) ar r * (r.uf3 : ℝ≥0∞)) = ∑' r1, G.idealSample 2 ar r1 * ((r1.uf3 : ℝ≥0∞) + Φ r1.w r1.ar) := fun ar => by
        unfold idealLvl1Loop; classical
        trans (∑' r, ∑' r1, G.idealSample 2 ar r1 * ((match r1.ar.oneSlot 1 (towerCoset cfg 1 r1.w) with
          | none => (G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w))).map fun (r2 : IdealRunRes cfg.m) =>
              (⟨r2.hit, r2.ar, r1.uf3 + r2.uf3, r1.uf2 + r2.uf2,
                r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
          | some wOld => if isShort (fun j => (r1.w j + wOld j) / 2) then
              PMF.pure (⟨true, r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none, r1.uf3, r1.uf2, r1.badStore, r1.nCalls⟩ : IdealRunRes cfg.m)
            else (G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none)).map fun (r2 : IdealRunRes cfg.m) =>
              (⟨r2.hit, r2.ar, r1.uf3 + r2.uf3, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)) r * (r.uf3 : ℝ≥0∞)))
        · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun r1 => mul_assoc _ _ _
        rw [tsum_comm]; refine tsum_congr fun r1 => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSample 2 ar r1 * ·) ?_
        dsimp only [Φ]; cases hos : r1.ar.oneSlot 1 (towerCoset cfg 1 r1.w) with
        | none =>
          trans (∑' r, ∑' r2, (if r = (⟨r2.hit, r2.ar, r1.uf3 + r2.uf3, r1.uf2 + r2.uf2, r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m) then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 else 0) * (r.uf3 : ℝ≥0∞))
          · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          have hmap_in : ∀ r2 : IdealRunRes cfg.m,
              (∑' r : IdealRunRes cfg.m, (if r = (⟨r2.hit, r2.ar, r1.uf3 + r2.uf3, r1.uf2 + r2.uf2, r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
                then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 else 0) * (r.uf3 : ℝ≥0∞)) =
              G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 * (r1.uf3 : ℝ≥0∞) +
              G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 * (r2.uf3 : ℝ≥0∞) := fun r2 => by
            rw [tsum_eq_single (⟨r2.hit, r2.ar, r1.uf3 + r2.uf3, r1.uf2 + r2.uf2, r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
              (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]; dsimp only; rw [Nat.cast_add, mul_add]
          rw [tsum_congr hmap_in, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        | some wOld =>
          by_cases hsh : isShort (fun j => (r1.w j + wOld j) / 2) = true
          · simp only [hsh, ↓reduceIte]; rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul, add_zero]
          · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
            trans (∑' r, ∑' r2, (if r = (⟨r2.hit, r2.ar, r1.uf3 + r2.uf3, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m) then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 else 0) * (r.uf3 : ℝ≥0∞))
            · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
            rw [tsum_comm]
            have hmap_in : ∀ r2 : IdealRunRes cfg.m,
                (∑' r : IdealRunRes cfg.m, (if r = (⟨r2.hit, r2.ar, r1.uf3 + r2.uf3, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
                  then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 else 0) * (r.uf3 : ℝ≥0∞)) =
                G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 * (r1.uf3 : ℝ≥0∞) +
                G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 * (r2.uf3 : ℝ≥0∞) := fun r2 => by
              rw [tsum_eq_single (⟨r2.hit, r2.ar, r1.uf3 + r2.uf3, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
                (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]; dsimp only; rw [Nat.cast_add, mul_add]
            rw [tsum_congr hmap_in, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hfold ar)]
      have h := G.idealSample2_pot3_cont S hS Φ ((n : ℝ≥0∞) * (3 * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap))) fun S2 hS2 c2 p_W hpW_supp => by
        let S_pop : FullSkel cfg := ⟨S2.hi, S2.qs3, Function.update S2.qs2 c2 (S2.qs2 c2).tail, S2.os1⟩
        have hSp := G.pop2_valid S2 hS2 c2
        calc (∑' w, p_W w * ∑' ar', fullArenaPMF S_pop ar' * Φ w ar')
            ≤ ∑' w, p_W w * (G.pot3 S_pop + (n : ℝ≥0∞) * (3 * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap))) := by
              refine tsum_le_tsum fun w => ?_
              by_cases hw : p_W w = 0
              · simp only [hw, zero_mul, le_refl]
              · refine mul_le_mul_of_nonneg_left ?_ zero_le
                have hwm := hpW_supp w hw
                have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 1) (by omega) w
                have hmap_ar : ∀ (p : PMF (TowerArenaState cfg.m)) (f : TowerArenaState cfg.m → TowerArenaState cfg.m) (g : TowerArenaState cfg.m → ℝ≥0∞),
                    (∑' a, p a * g (f a)) = ∑' ar', p.map f ar' * g ar' := fun p f g => by
                  classical
                  symm
                  trans (∑' ar', ∑' a, p a * ((if ar' = f a then (1 : ℝ≥0∞) else 0) * g ar'))
                  · exact tsum_congr fun ar' => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun a => by by_cases he : ar' = f a <;> simp only [he, ↓reduceIte, one_mul, zero_mul, mul_zero]
                  rw [tsum_comm]; exact tsum_congr fun a => by rw [tsum_eq_single (f a) (fun ar' hne => by rw [ite_eq_right hne, zero_mul, mul_zero]), ite_eq_left rfl, one_mul]
                have hstep_os1 : ∀ (Sp : FullSkel cfg), G.fullSkelValid Sp → Sp.qs3 = S_pop.qs3 →
                    ∀ v : Option (Fin cfg.m → ℤ),
                    (∀ u, v = some u → cfg.lvlMem 2 u ∧ towerCoset cfg 1 u = towerCoset cfg 1 w) →
                    (∑' ar', fullArenaPMF Sp ar' * ∑' r2, G.idealLvl1Loop n (ar'.setOneSlot 1 (towerCoset cfg 1 w) v) r2 * (r2.uf3 : ℝ≥0∞)) ≤
                      G.pot3 S_pop + (n : ℝ≥0∞) * (3 * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap)) := fun Sp hSp' hq3_eq v hv => by
                  let Sv : FullSkel cfg := ⟨Sp.hi, Sp.qs3, Sp.qs2, fun c' => if c' = towerCoset cfg 1 w then v else Sp.os1 c'⟩
                  have hSv : G.fullSkelValid Sv :=
                    ⟨hSp'.1, hSp'.2.1, hSp'.2.2.1, fun c' u hu => by
                      dsimp only [Sv] at hu; by_cases hc : c' = towerCoset cfg 1 w
                      · rw [ite_eq_left hc] at hu; exact ⟨hc.symm ▸ hc_lt, (hv u hu).1, hc.symm ▸ (hv u hu).2⟩
                      · rw [ite_eq_right hc] at hu; exact hSp'.2.2.2 c' u hu⟩
                  have hrew_ar : (∑' ar', fullArenaPMF Sp ar' * ∑' r2, G.idealLvl1Loop n (ar'.setOneSlot 1 (towerCoset cfg 1 w) v) r2 * (r2.uf3 : ℝ≥0∞)) =
                      ∑' ar', fullArenaPMF Sv ar' * ∑' r2, G.idealLvl1Loop n ar' r2 * (r2.uf3 : ℝ≥0∞) := by
                    rw [hmap_ar (fullArenaPMF Sp) (fun ar => ar.setOneSlot 1 (towerCoset cfg 1 w) v) (fun ar' => ∑' r2, G.idealLvl1Loop n ar' r2 * (r2.uf3 : ℝ≥0∞)),
                        fullArenaPMF_setOneSlot1 Sp (towerCoset cfg 1 w) v]
                  have hpot_eq : G.pot3 Sv = G.pot3 S_pop := by unfold pot3; dsimp only [Sv]; rw [hq3_eq]
                  rw [hrew_ar, ← hpot_eq]; exact ih Sv hSv
                cases hos : S_pop.os1 (towerCoset cfg 1 w) with
                | some wOld =>
                  by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true
                  · have : ∀ ar', fullArenaPMF S_pop ar' * Φ w ar' = 0 := fun ar' => by
                      by_cases har' : fullArenaPMF S_pop ar' = 0
                      · simp only [har', zero_mul]
                      · dsimp only [Φ]; rw [(fullArenaPMF_low_props S_pop ar' har').2.2, hos]; dsimp only; rw [ite_eq_left hsh, mul_zero]
                    rw [tsum_congr this, tsum_zero]; exact zero_le
                  · refine (le_of_eq (tsum_congr fun ar' => ?_)).trans (hstep_os1 S_pop hSp rfl none fun _ h => by cases h)
                    by_cases har' : fullArenaPMF S_pop ar' = 0
                    · simp only [har', zero_mul]
                    · dsimp only [Φ]; rw [(fullArenaPMF_low_props S_pop ar' har').2.2, hos]; dsimp only; rw [ite_eq_right hsh]
                | none =>
                  refine (le_of_eq (tsum_congr fun ar' => ?_)).trans (hstep_os1 S_pop hSp rfl (some w) fun u hu => by cases hu; exact ⟨hwm, rfl⟩)
                  by_cases har' : fullArenaPMF S_pop ar' = 0
                  · simp only [har', zero_mul]
                  · dsimp only [Φ]; rw [(fullArenaPMF_low_props S_pop ar' har').2.2, hos]
          _ = G.pot3 S_pop + (n : ℝ≥0∞) * (3 * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap)) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      calc _ ≤ G.pot3 S + (n : ℝ≥0∞) * (3 * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap)) + 3 * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := h
        _ = G.pot3 S + ((n + 1 : ℕ) : ℝ≥0∞) * (3 * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap)) := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  -- Step B: `idealWarmup 2 t` + Step C: `idealWarmup 3`
  have hw2_bind : ∀ (t : ℕ) (S : FullSkel cfg), G.fullSkelValid S →
      (∑' ar, fullArenaPMF S ar * ∑' r, (G.idealWarmup 2 t ar).bind (fun w2 =>
        (G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar).map fun r1 =>
          (⟨r1.hit, r1.ar, w2.uf3 + r1.uf3, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m)) r * (r.uf3 : ℝ≥0∞)) ≤
        G.pot3 S + ((3 * (cfg.n1Outer * cfg.n1Inner) + t : ℕ) : ℝ≥0∞) * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := by
    have hsplit_run : ∀ (p : PMF (IdealRes cfg.m)) (k : TowerArenaState cfg.m → PMF (IdealRunRes cfg.m)),
        (∑' r, (p.bind fun a => (k a.ar).map fun r1 =>
          (⟨r1.hit, r1.ar, a.uf3 + r1.uf3, a.uf2 + r1.uf2, a.badStore + r1.badStore, a.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m)) r * (r.uf3 : ℝ≥0∞)) =
        ∑' a, p a * ((a.uf3 : ℝ≥0∞) + ∑' r1, k a.ar r1 * (r1.uf3 : ℝ≥0∞)) := fun p k => by
      classical
      trans (∑' r : IdealRunRes cfg.m, ∑' a : IdealRes cfg.m, p a * (((k a.ar).map fun r1 =>
        (⟨r1.hit, r1.ar, a.uf3 + r1.uf3, a.uf2 + r1.uf2, a.badStore + r1.badStore, a.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m)) r * (r.uf3 : ℝ≥0∞)))
      · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun a => mul_assoc _ _ _
      rw [tsum_comm]; refine tsum_congr fun a => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (p a * ·) ?_
      trans (∑' r : IdealRunRes cfg.m, ∑' r1 : IdealRunRes cfg.m, (if r = ⟨r1.hit, r1.ar, a.uf3 + r1.uf3, a.uf2 + r1.uf2, a.badStore + r1.badStore, a.nCalls + r1.nCalls⟩ then k a.ar r1 else 0) * (r.uf3 : ℝ≥0∞))
      · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      have hin : ∀ r1 : IdealRunRes cfg.m, (∑' r : IdealRunRes cfg.m, (if r = ⟨r1.hit, r1.ar, a.uf3 + r1.uf3, a.uf2 + r1.uf2, a.badStore + r1.badStore, a.nCalls + r1.nCalls⟩ then k a.ar r1 else 0) * (r.uf3 : ℝ≥0∞)) =
          k a.ar r1 * (a.uf3 : ℝ≥0∞) + k a.ar r1 * (r1.uf3 : ℝ≥0∞) := fun r1 => by
        rw [tsum_eq_single _ (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]; dsimp only; rw [Nat.cast_add, mul_add]
      rw [tsum_congr hin, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    intro t; induction t with
    | zero =>
      intro S hS
      have heq : ∀ ar, (∑' r, (G.idealWarmup 2 0 ar).bind (fun w2 =>
          (G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar).map fun r1 =>
            (⟨r1.hit, r1.ar, w2.uf3 + r1.uf3, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m)) r * (r.uf3 : ℝ≥0∞)) =
          ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) ar r1 * (r1.uf3 : ℝ≥0∞) := fun ar => by
        rw [hsplit_run]; unfold idealWarmup; rw [tsum_eq_single _ (fun a ha => by rw [PMF.pure_apply_of_ne _ _ ha, zero_mul]), PMF.pure_apply_self, one_mul]; simp only [Nat.cast_zero, zero_add]
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (heq ar)]
      exact (hl1 (cfg.n1Outer * cfg.n1Inner) S hS).trans_eq (by rw [Nat.add_zero]; push_cast; ring)
    | succ t ih =>
      intro S hS
      let Φ := fun ar1 => ∑' r, (G.idealWarmup 2 t ar1).bind (fun w2 =>
        (G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar).map fun r1 =>
          (⟨r1.hit, r1.ar, w2.uf3 + r1.uf3, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m)) r * (r.uf3 : ℝ≥0∞)
      have heq : ∀ ar, (∑' r, (G.idealWarmup 2 (t + 1) ar).bind (fun w2 =>
          (G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar).map fun r1 =>
            (⟨r1.hit, r1.ar, w2.uf3 + r1.uf3, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m)) r * (r.uf3 : ℝ≥0∞)) =
          ∑' s, G.idealSupplyOne 2 ar s * ((s.uf3 : ℝ≥0∞) + Φ s.ar) := fun ar => by
        rw [hsplit_run]; unfold idealWarmup; classical
        trans (∑' a : IdealRes cfg.m, ∑' s : IdealRes cfg.m, G.idealSupplyOne 2 ar s * (((G.idealWarmup 2 t s.ar).map fun r2 =>
          (⟨r2.w, r2.ar, s.uf3 + r2.uf3, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ : IdealRes cfg.m)) a * ((a.uf3 : ℝ≥0∞) + ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) a.ar r1 * (r1.uf3 : ℝ≥0∞))))
        · exact tsum_congr fun a => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s => mul_assoc _ _ _
        rw [tsum_comm]; refine tsum_congr fun s => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 2 ar s * ·) ?_
        trans (∑' a : IdealRes cfg.m, ∑' r2 : IdealRes cfg.m, (if a = ⟨r2.w, r2.ar, s.uf3 + r2.uf3, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ then G.idealWarmup 2 t s.ar r2 else 0) * ((a.uf3 : ℝ≥0∞) + ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) a.ar r1 * (r1.uf3 : ℝ≥0∞)))
        · exact tsum_congr fun a => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]
        have hin : ∀ r2 : IdealRes cfg.m, (∑' a : IdealRes cfg.m, (if a = ⟨r2.w, r2.ar, s.uf3 + r2.uf3, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ then G.idealWarmup 2 t s.ar r2 else 0) * ((a.uf3 : ℝ≥0∞) + ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) a.ar r1 * (r1.uf3 : ℝ≥0∞))) =
            G.idealWarmup 2 t s.ar r2 * (s.uf3 : ℝ≥0∞) + G.idealWarmup 2 t s.ar r2 * ((r2.uf3 : ℝ≥0∞) + ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) r2.ar r1 * (r1.uf3 : ℝ≥0∞)) := fun r2 => by
          rw [tsum_eq_single (⟨r2.w, r2.ar, s.uf3 + r2.uf3, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ : IdealRes cfg.m)
            (fun a ha => by rw [ite_eq_right ha, zero_mul]), ite_eq_left rfl]; dsimp only; rw [Nat.cast_add]; ring
        rw [tsum_congr hin, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; exact congrArg ((s.uf3 : ℝ≥0∞) + ·) (hsplit_run _ _).symm
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (heq ar)]
      have h := G.idealSupply2_pot3_cont S hS Φ (((3 * (cfg.n1Outer * cfg.n1Inner) + t : ℕ) : ℝ≥0∞) * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap)) ih
      calc _ ≤ G.pot3 S + ((3 * (cfg.n1Outer * cfg.n1Inner) + t : ℕ) : ℝ≥0∞) * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) + ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := h
        _ = G.pot3 S + ((3 * (cfg.n1Outer * cfg.n1Inner) + (t + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := by
          rw [show 3 * (cfg.n1Outer * cfg.n1Inner) + (t + 1) = (3 * (cfg.n1Outer * cfg.n1Inner) + t) + 1 by omega]; push_cast; ring
  -- Stitch `idealWarmup 3` → `hw2_bind cfg.warm2`!
  let Φ2 := fun ar1 => ∑' r, (G.idealWarmup 2 cfg.warm2 ar1).bind (fun w2 =>
    (G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar).map fun r1 =>
      (⟨r1.hit, r1.ar, w2.uf3 + r1.uf3, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m)) r * (r.uf3 : ℝ≥0∞)
  have hrun_eq : (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * (r.uf3 : ℝ≥0∞)) =
      ∑' ar, fullArenaPMF G.fullSkelEmpty ar * ∑' w3, G.idealWarmup 3 cfg.warm3 ar w3 * Φ2 w3.ar := by
    rw [G.fullArenaPMF_empty, tsum_eq_single (TowerArenaState.empty cfg.m) (fun ar har => by rw [PMF.pure_apply_of_ne _ _ har, zero_mul]), PMF.pure_apply_self, one_mul]
    unfold idealTowerRun; classical
    trans (∑' r : IdealRunRes cfg.m, ∑' w3 : IdealRes cfg.m, G.idealWarmup 3 cfg.warm3 (TowerArenaState.empty cfg.m) w3 *
      (((G.idealWarmup 2 cfg.warm2 w3.ar).bind fun w2 => (G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar).map fun r1 =>
        (⟨r1.hit, r1.ar, w3.uf3 + w2.uf3 + r1.uf3, w3.uf2 + w2.uf2 + r1.uf2, w3.badStore + w2.badStore + r1.badStore, w3.nCalls + w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m)) r * (r.uf3 : ℝ≥0∞)))
    · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; refine tsum_congr fun w3 => ?_; rw [mul_assoc]
    rw [tsum_comm]; refine tsum_congr fun w3 => ?_
    by_cases hw3 : G.idealWarmup 3 cfg.warm3 (TowerArenaState.empty cfg.m) w3 = 0
    · simp only [hw3, zero_mul, tsum_zero]
    · have h0 := huf3_w3 cfg.warm3 _ w3 hw3
      rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealWarmup 3 cfg.warm3 _ w3 * ·) ?_
      have hproj : ∀ (mk : IdealRes cfg.m → IdealRunRes cfg.m → IdealRunRes cfg.m),
          (∀ w2 r1, (mk w2 r1).uf3 = w2.uf3 + r1.uf3) →
          (∑' i : IdealRunRes cfg.m, ((G.idealWarmup 2 cfg.warm2 w3.ar).bind fun w2 =>
            (G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar).map (mk w2)) i * (i.uf3 : ℝ≥0∞)) =
          ∑' w2, G.idealWarmup 2 cfg.warm2 w3.ar w2 * ((w2.uf3 : ℝ≥0∞) + ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar r1 * (r1.uf3 : ℝ≥0∞)) := fun mk hmk => by
        trans (∑' i : IdealRunRes cfg.m, ∑' w2 : IdealRes cfg.m, G.idealWarmup 2 cfg.warm2 w3.ar w2 *
          (((G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar).map (mk w2)) i * (i.uf3 : ℝ≥0∞)))
        · exact tsum_congr fun i => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun w2 => mul_assoc _ _ _
        rw [tsum_comm]; refine tsum_congr fun w2 => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealWarmup 2 cfg.warm2 w3.ar w2 * ·) ?_
        trans (∑' i : IdealRunRes cfg.m, ∑' r1 : IdealRunRes cfg.m, (if i = mk w2 r1 then G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar r1 else 0) * (i.uf3 : ℝ≥0∞))
        · exact tsum_congr fun i => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]
        have hin : ∀ r1 : IdealRunRes cfg.m,
            (∑' i : IdealRunRes cfg.m, (if i = mk w2 r1 then G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar r1 else 0) * (i.uf3 : ℝ≥0∞)) =
            G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar r1 * (w2.uf3 : ℝ≥0∞) +
            G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar r1 * (r1.uf3 : ℝ≥0∞) := fun r1 => by
          rw [tsum_eq_single (mk w2 r1) (fun i hi => by rw [ite_eq_right hi, zero_mul]), ite_eq_left rfl, hmk, Nat.cast_add, mul_add]
        rw [tsum_congr hin, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [hproj _ (fun w2 r1 => by dsimp only; rw [h0, Nat.zero_add])]
      exact (hproj _ (fun _ _ => rfl)).symm
  rw [hrun_eq]
  set D3 : ℕ := 3 * (cfg.n1Outer * cfg.n1Inner) + cfg.warm2
  let p_min3 : ℝ := G.qMin3 / G.K 3
  let r3 : ℝ := 1 - (1 - G.lam3) * p_min3
  have hpm3_0 : 0 < p_min3 := div_pos G.hqMin3_pos hK3p
  have hpm3_1 : p_min3 ≤ 1 := by
    have c0 : Fin (2 ^ (cfg.desc 3).a) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
    exact (div_le_one hK3p).mpr ((G.hq3_cos_ge c0).trans ((G.idealCoset_le_one 3 (by decide) (by omega) c0).trans hK3))
  have hr3_0 : 0 ≤ r3 := by dsimp only [r3]; nlinarith only [hl0, hl1, hpm3_0, hpm3_1]
  have hstep_w3 : ∀ t (S : FullSkel cfg), G.fullSkelValid S →
      (∑' ar, fullArenaPMF S ar * ∑' w3, G.idealWarmup 3 t ar w3 * Φ2 w3.ar) ≤
        ENNReal.ofReal ((G.lam3 / (1 - G.lam3)) * ∑ c : Fin (2 ^ (cfg.desc 3).a),
          (r3 ^ t * (G.lam3 ^ (S.qs3 c).length - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap)) +
        (D3 : ℝ≥0∞) * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := fun t => by
    induction t with
    | zero =>
      intro S hS; unfold idealWarmup
      have hrew : ∀ ar, (∑' w3, PMF.pure (⟨0, ar, 0, 0, 0, 0⟩ : IdealRes cfg.m) w3 * Φ2 w3.ar) = Φ2 ar := fun ar => by
        rw [tsum_eq_single _ (fun w3 hw => by rw [PMF.pure_apply_of_ne _ _ hw, zero_mul]), PMF.pure_apply_self, one_mul]
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hrew ar)]
      simp only [pow_zero, one_mul, sub_add_cancel]
      exact hw2_bind cfg.warm2 S hS
    | succ t ih =>
      intro S hS
      let Ψ_t := fun ar1 => ∑' w3, G.idealWarmup 3 t ar1 w3 * Φ2 w3.ar
      have hfold_w : ∀ ar, (∑' w3, G.idealWarmup 3 (t + 1) ar w3 * Φ2 w3.ar) =
          ∑' s, G.idealSupplyOne 3 ar s * Ψ_t s.ar := fun ar => by
        unfold idealWarmup; classical
        trans (∑' w3 : IdealRes cfg.m, ∑' s : IdealRes cfg.m, G.idealSupplyOne 3 ar s *
          (((G.idealWarmup 3 t s.ar).map fun r2 => (⟨r2.w, r2.ar, s.uf3 + r2.uf3, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ : IdealRes cfg.m)) w3 * Φ2 w3.ar))
        · exact tsum_congr fun w3 => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s => mul_assoc _ _ _
        rw [tsum_comm]; refine tsum_congr fun s => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 3 ar s * ·) ?_
        trans (∑' w3 : IdealRes cfg.m, ∑' r2 : IdealRes cfg.m, (if w3 = ⟨r2.w, r2.ar, s.uf3 + r2.uf3, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ then G.idealWarmup 3 t s.ar r2 else 0) * Φ2 w3.ar)
        · exact tsum_congr fun w3 => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]; exact tsum_congr fun r2 => by rw [tsum_eq_single _ (fun w3 hw => by rw [ite_eq_right hw, zero_mul]), ite_eq_left rfl]
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hfold_w ar)]
      let rhs := ENNReal.ofReal ((G.lam3 / (1 - G.lam3)) * ∑ c : Fin (2 ^ (cfg.desc 3).a),
          (r3 ^ (t + 1) * (G.lam3 ^ (S.qs3 c).length - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap)) +
        (D3 : ℝ≥0∞) * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap)
      suffices h : (∑' ar, fullArenaPMF S ar * ∑' s, G.idealSupplyOne 3 ar s * ((0 : ℝ≥0∞) * (s.badStore : ℝ≥0∞) + Ψ_t s.ar)) ≤
          rhs + (0 : ℝ≥0∞) * (G.hiBadUnit 4 + G.hiBadRem S.hi 4 + ENNReal.ofReal (G.K 3 * G.babaiTail 3)) by
        simpa only [zero_mul, zero_add, add_zero] using h
      refine G.idealSupply3_full_eval 0 S hS Ψ_t rhs ?_
      intro S_hi' hS_hi' p_w hp_w; simp only [zero_mul, add_zero]
      let p := fun c' : Fin (2 ^ (cfg.desc 3).a) => ∑' w, if towerCoset cfg 3 w = c'.val then pmfR p_w w else 0
      have hp_nn : ∀ c' : Fin (2 ^ (cfg.desc 3).a), 0 ≤ p c' := fun c' => coset_real_nn p_w c'
      have hp_sum1 : ∑ c', p c' = 1 := sum_coset_real_eq_one G.hValid (l := 3) (by decide) (by omega) p_w
      have hterm_nn : ∀ c c' : Fin (2 ^ (cfg.desc 3).a),
          0 ≤ r3 ^ t * (G.lam3 ^ (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c).length) - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap := fun c c' =>
        add_nonneg (mul_nonneg (pow_nonneg hr3_0 t) (sub_nonneg.mpr (pow_le_pow_of_le_one hl0.le G.lam3_bds.2.le (by split_ifs <;> [exact Nat.min_le_left _ _; exact (hS.2.1 c).1])))) (pow_nonneg hl0.le _)
      have hcos_step : ∀ c : Fin (2 ^ (cfg.desc 3).a),
          ∑ c' : Fin (2 ^ (cfg.desc 3).a), p c' * (r3 ^ t * (G.lam3 ^ (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c).length) - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap) ≤
            r3 ^ (t + 1) * (G.lam3 ^ (S.qs3 c).length - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap := fun c => by
        have hp_c_ge : p_min3 ≤ p c := (div_le_div_of_nonneg_right (G.hq3_cos_ge c) hK3p.le).trans (G.coset_prob_bds_real 3 (by decide) (by omega) hp_w c).1
        have h1 := Finset.add_sum_erase Finset.univ (fun c' => p c' * (r3 ^ t * (G.lam3 ^ (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c).length) - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap)) (Finset.mem_univ c)
        have h2 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ c)
        have her : ∑ c' ∈ Finset.univ.erase c, p c' = 1 - p c := by linarith only [h2, hp_sum1]
        have heq : ∑ c' ∈ Finset.univ.erase c, p c' * (r3 ^ t * (G.lam3 ^ (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c).length) - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap) =
            (1 - p c) * (r3 ^ t * (G.lam3 ^ (S.qs3 c).length - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap) := by
          rw [Finset.sum_congr rfl fun c' hc' => by rw [ite_eq_right (Finset.mem_erase.mp hc').1], ← Finset.sum_mul, her]
        rw [← h1, ite_eq_left rfl, heq, show p c * (r3 ^ t * (G.lam3 ^ min cfg.fifoCap ((S.qs3 c).length + 1) - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap) +
            (1 - p c) * (r3 ^ t * (G.lam3 ^ (S.qs3 c).length - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap) =
          r3 ^ t * ((1 - p c) * (G.lam3 ^ (S.qs3 c).length - G.lam3 ^ cfg.fifoCap) + p c * (G.lam3 ^ min cfg.fifoCap ((S.qs3 c).length + 1) - G.lam3 ^ cfg.fifoCap)) + G.lam3 ^ cfg.fifoCap by ring]
        have hmul := mul_le_mul_of_nonneg_left (supply_g_step hl0 G.lam3_bds.2 hpm3_0.le hp_c_ge (hS.2.1 c).1) (pow_nonneg hr3_0 t)
        have : r3 ^ t * (r3 * (G.lam3 ^ (S.qs3 c).length - G.lam3 ^ cfg.fifoCap)) = r3 ^ (t + 1) * (G.lam3 ^ (S.qs3 c).length - G.lam3 ^ cfg.fifoCap) := by rw [pow_succ]; ring
        linarith only [hmul, this]
      calc (∑ c', ENNReal.ofReal (p c') * _)
          ≤ ∑ c' : Fin (2 ^ (cfg.desc 3).a), ENNReal.ofReal (p c') *
              (ENNReal.ofReal ((G.lam3 / (1 - G.lam3)) * ∑ c : Fin (2 ^ (cfg.desc 3).a),
                (r3 ^ t * (G.lam3 ^ (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c).length) - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap)) +
              (D3 : ℝ≥0∞) * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap)) := by
            refine Finset.sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left ?_ zero_le
            have hSv := G.supply3_push_valid S hS S_hi' hS_hi' p_w hp_w c'; dsimp only at hSv
            have hlen : ∀ c, ((if (S.qs3 c').length < cfg.fifoCap then (⟨S_hi', Function.update S.qs3 c' (S.qs3 c' ++ [if h : 0 < ∑' w, if towerCoset cfg 3 w = c'.val then pmfR p_w w else 0 then condCosetPMF cfg 3 c'.val p_w h else G.idealCosetPMF 3 (by decide) (by omega) c']), S.qs2, S.os1⟩ : FullSkel cfg) else ⟨S_hi', S.qs3, S.qs2, S.os1⟩).qs3 c).length =
                if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c).length := fun c => by
              have hcap := (hS.2.1 c).1
              by_cases hlt : (S.qs3 c').length < cfg.fifoCap
              · rw [ite_eq_left hlt]; dsimp only
                by_cases hc : c' = c
                · subst hc; rw [Function.update_self, List.length_append, List.length_singleton, ite_eq_left rfl, Nat.min_eq_right (by omega)]
                · rw [Function.update_of_ne (Ne.symm hc), ite_eq_right hc]
              · rw [ite_eq_right hlt]; dsimp only
                by_cases hc : c' = c
                · subst hc; rw [ite_eq_left rfl, Nat.min_eq_left (by omega : cfg.fifoCap ≤ (S.qs3 c').length + 1)]; exact le_antisymm hcap (Nat.le_of_not_lt hlt)
                · rw [ite_eq_right hc]
            have h := ih _ hSv
            rwa [show (∑ c : Fin (2 ^ (cfg.desc 3).a), (r3 ^ t * (G.lam3 ^ ((if (S.qs3 c').length < cfg.fifoCap then (⟨S_hi', Function.update S.qs3 c' (S.qs3 c' ++ [if h : 0 < ∑' w, if towerCoset cfg 3 w = c'.val then pmfR p_w w else 0 then condCosetPMF cfg 3 c'.val p_w h else G.idealCosetPMF 3 (by decide) (by omega) c']), S.qs2, S.os1⟩ : FullSkel cfg) else ⟨S_hi', S.qs3, S.qs2, S.os1⟩).qs3 c).length - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap)) =
                ∑ c, (r3 ^ t * (G.lam3 ^ (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c).length) - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap) from
              Finset.sum_congr rfl fun c _ => by rw [hlen c]] at h
        _ = ENNReal.ofReal (∑ c', p c' * ((G.lam3 / (1 - G.lam3)) * ∑ c, (r3 ^ t * (G.lam3 ^ (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c).length) - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap))) +
              (D3 : ℝ≥0∞) * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := by
            simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun c' _ => hp_nn c', hp_sum1, ENNReal.ofReal_one, one_mul]
            congr 1; rw [ENNReal.ofReal_sum_of_nonneg fun c' _ => mul_nonneg (hp_nn c') (mul_nonneg hwFac0.le (Finset.sum_nonneg fun c _ => hterm_nn c c'))]
            exact Finset.sum_congr rfl fun c' _ => (ENNReal.ofReal_mul (hp_nn c')).symm
        _ ≤ rhs := by
            dsimp only [rhs]; refine add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _
            have hswap : (∑ c', p c' * ((G.lam3 / (1 - G.lam3)) * ∑ c, (r3 ^ t * (G.lam3 ^ (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c).length) - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap))) =
                (G.lam3 / (1 - G.lam3)) * ∑ c, ∑ c', p c' * (r3 ^ t * (G.lam3 ^ (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c).length) - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap) := by
              rw [show (∑ c', p c' * ((G.lam3 / (1 - G.lam3)) * ∑ c, (r3 ^ t * (G.lam3 ^ (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c).length) - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap))) =
                (G.lam3 / (1 - G.lam3)) * ∑ c', ∑ c, p c' * (r3 ^ t * (G.lam3 ^ (if c' = c then min cfg.fifoCap ((S.qs3 c).length + 1) else (S.qs3 c).length) - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap) by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c' _ => ?_; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring]
              rw [Finset.sum_comm]
            rw [hswap]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcos_step c) hwFac0.le
  calc _ ≤ ENNReal.ofReal ((G.lam3 / (1 - G.lam3)) * ∑ c : Fin (2 ^ (cfg.desc 3).a),
            (r3 ^ cfg.warm3 * (G.lam3 ^ (G.fullSkelEmpty.qs3 c).length - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap)) +
            (D3 : ℝ≥0∞) * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := hstep_w3 cfg.warm3 G.fullSkelEmpty G.fullSkelEmpty_valid
    _ ≤ ENNReal.ofReal ((G.lam3 / (1 - G.lam3)) * (2 ^ (cfg.desc 3).a : ℝ) *
            (r3 ^ cfg.warm3 + G.K 3 ^ 2 * G.lam3 ^ cfg.fifoCap)) +
            (D3 : ℝ≥0∞) * ENNReal.ofReal (G.lam3 ^ cfg.fifoCap) := by
        refine add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hwFac0.le
        calc (∑ c : Fin (2 ^ (cfg.desc 3).a), (r3 ^ cfg.warm3 * (G.lam3 ^ (G.fullSkelEmpty.qs3 c).length - G.lam3 ^ cfg.fifoCap) + G.lam3 ^ cfg.fifoCap))
            ≤ ∑ _c : Fin (2 ^ (cfg.desc 3).a), (r3 ^ cfg.warm3 + G.K 3 ^ 2 * G.lam3 ^ cfg.fifoCap) :=
              Finset.sum_le_sum fun c _ => by
                have hemp : (G.fullSkelEmpty.qs3 c).length = 0 := rfl
                rw [hemp, pow_zero]
                nlinarith only [pow_nonneg hr3_0 cfg.warm3, pow_nonneg hl0.le cfg.fifoCap, hR1]
          _ = (2 ^ (cfg.desc 3).a : ℝ) * (r3 ^ cfg.warm3 + G.K 3 ^ 2 * G.lam3 ^ cfg.fifoCap) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; rfl
    _ = ENNReal.ofReal G.uf3Bound := by
        unfold uf3Bound; dsimp only [D3, r3, p_min3]; rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add ?_ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hl0.le _))]; rfl
        have hr0 : 0 ≤ 1 - (1 - G.lam3) * (G.qMin3 / G.K 3) := hr3_0
        positivity

end GoodTowerData
end Submission.Tower
