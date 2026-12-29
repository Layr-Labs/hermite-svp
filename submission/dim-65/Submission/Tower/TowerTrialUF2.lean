import Submission.Tower.TowerTrialStep

/-!
# 1-FIFO Ideal Level-2 Underflow Bound (`TowerTrialUF2`)

Proves `idealTowerRun_uf2_le : E[r.uf2] ≤ ENNReal.ofReal G.uf2Bound` directly on top of
`TowerTrialStep` (with Level 3 folded into the 1-slot upper arena, `R_2 = K_2^2 < 2`,
`λ_2 = K_2^2 / 2 < 1`, and ZERO `qs3` / `warm3` coupling!).

Zero `sorry`, zero `native_decide`, zero bare `by simp`, zero bare `linarith`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators ENNReal
open Submission.Klein Submission.Math.GaussianPoisson Submission.Math.TowerDistortion

namespace GoodTowerData

variable {cfg : TowerConfig} {sb : Nat} {isShort : (Fin cfg.m → Int) → Bool}
variable (G : GoodTowerData cfg sb isShort)

private noncomputable def idealCosetMass2 (c : Fin (2 ^ (cfg.desc 2).a)) : ℝ :=
  (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w},
    gaussianRho (G.s 2) (G.emb (fun j => G.rep 2 (by decide) (by have := G.hValid.hLf4; omega) c j + 2 * u.val j))) / G.Z 2

private noncomputable def pMin2 (c : Fin (2 ^ (cfg.desc 2).a)) : ℝ :=
  G.idealCosetMass2 c / G.K 2

private theorem pMin2_bds (c : Fin (2 ^ (cfg.desc 2).a)) : 0 ≤ G.pMin2 c ∧ G.pMin2 c ≤ 1 := by
  have hLf4 := G.hValid.hLf4
  have hK2 := G.K2_ge1; have hK2p := G.K2_pos
  have hqc_nn : 0 ≤ G.idealCosetMass2 c :=
    div_nonneg (tsum_nonneg fun _ => (gaussianRho_pos _ _).le) (G.hZ_pos 2 (by omega)).le
  exact ⟨div_nonneg hqc_nn hK2p.le,
    (div_le_one hK2p).mpr ((G.idealCoset_le_one 2 (by decide) (by omega) c).trans hK2)⟩

private theorem coset2_of_good_bds {p_Z : PMF (Fin cfg.m → ℤ)} (hpZ : G.IsGoodLvlDist 2 (G.K 2) p_Z)
    (c : Fin (2 ^ (cfg.desc 2).a)) :
    G.pMin2 c ≤ (∑' z, if towerCoset cfg 2 z = c.val then pmfR p_Z z else 0) ∧
    (∑' z, if towerCoset cfg 2 z = c.val then pmfR p_Z z else 0) ≤ G.K 2 ^ 2 * G.pMin2 c := by
  have hLf4 := G.hValid.hLf4
  have hK2p := G.K2_pos
  have hq2_sum : Summable (fun z : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w} =>
      gaussianRho (G.s 2) (G.emb z.val) / G.Z 2) := (G.hZ_sum 2 (by omega)).summable.div_const _
  have hq2_one : (∑' z : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w},
      gaussianRho (G.s 2) (G.emb z.val) / G.Z 2) = 1 := by
    rw [tsum_div_const, (G.hZ_sum 2 (by omega)).tsum_eq, div_self (G.hZ_pos 2 (by omega)).ne']
  have hpZ_sum : Summable (fun z : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w} => pmfR p_Z z.val) :=
    (pmfR_summable p_Z).subtype _
  have hpZ_one : (∑' z : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w}, pmfR p_Z z.val) = 1 :=
    tsum_pmfR_subtype (cfg.lvlMem 3) p_Z hpZ.1
  have hpt := hpZ.2.pointwise_bounds (fun _ => div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos 2 (by omega)).le)
    hpZ_sum hq2_sum hpZ_one hq2_one
  let f : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w} → (Fin cfg.m → ℤ) :=
    fun u j => G.rep 2 (by decide) (by omega) c j + 2 * u.val j
  have hinj : Function.Injective f := fun u1 u2 heq =>
    Subtype.ext <| funext fun j => by have hj := congrFun heq j; dsimp only [f] at hj; omega
  have heq_p : (∑' z, if towerCoset cfg 2 z = c.val then pmfR p_Z z else 0) =
      ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w}, pmfR p_Z (f u) := by
    rw [← tsum_subtype_eq_of_support_subset (s := Set.range f)]
    · rw [← Equiv.tsum_eq (Equiv.ofInjective f hinj)]
      refine tsum_congr fun u => ?_
      change (if towerCoset cfg 2 (f u) = c.val then pmfR p_Z (f u) else 0) = pmfR p_Z (f u)
      exact ite_eq_left (G.hrep_shift 2 (by decide) (by omega) c u).2
    · intro z hz; simp only [Function.mem_support, ne_eq] at hz
      by_cases hc : towerCoset cfg 2 z = c.val
      · rw [ite_eq_left hc] at hz
        have hne : p_Z z ≠ 0 := fun h0 => hz (by unfold pmfR; rw [h0, ENNReal.toReal_zero])
        obtain ⟨u, hu, _⟩ := G.hcos_rep 2 (by decide) (by omega) c z (hpZ.1 z hne) hc
        exact ⟨u, funext fun j => (hu j).symm⟩
      · rw [ite_eq_right hc] at hz; exact False.elim (hz rfl)
  have hsum_q : Summable (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w} =>
      gaussianRho (G.s 2) (G.emb (f u)) / G.Z 2) := (G.idealCoset_summable_pub 2 (by decide) (by omega) c).div_const _
  have hsum_p : Summable (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w} => pmfR p_Z (f u)) :=
    (pmfR_summable p_Z).comp_injective hinj
  have hqc : G.idealCosetMass2 c = ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w},
      gaussianRho (G.s 2) (G.emb (f u)) / G.Z 2 := (tsum_div_const).symm
  rw [heq_p]
  constructor
  · calc G.pMin2 c = (1 / G.K 2) * G.idealCosetMass2 c := by unfold pMin2; ring
      _ = ∑' u, (1 / G.K 2) * (gaussianRho (G.s 2) (G.emb (f u)) / G.Z 2) := by rw [hqc, tsum_mul_left]
      _ ≤ _ := (hsum_q.mul_left _).tsum_le_tsum (fun u => (hpt ⟨f u, (G.hrep_shift 2 (by decide) (by omega) c u).1⟩).1) hsum_p
  · calc _ ≤ ∑' u, G.K 2 * (gaussianRho (G.s 2) (G.emb (f u)) / G.Z 2) :=
          hsum_p.tsum_le_tsum (fun u => (hpt ⟨f u, (G.hrep_shift 2 (by decide) (by omega) c u).1⟩).2) (hsum_q.mul_left _)
      _ = G.K 2 * G.idealCosetMass2 c := by rw [tsum_mul_left, ← hqc]
      _ = G.K 2 ^ 2 * G.pMin2 c := by unfold pMin2; field_simp [hK2p.ne']

private noncomputable def pot2 (S : FullSkel cfg) : ℝ≥0∞ :=
  ENNReal.ofReal ((G.lam2 / (1 - G.lam2)) * ∑ c : Fin (2 ^ (cfg.desc 2).a), G.lam2 ^ (S.qs2 c).length)

private theorem huf2_ge3 : ∀ (lvl : ℕ) (hl3 : 3 ≤ lvl) (ar : TowerArenaState cfg.m) (r : IdealRes cfg.m),
    G.idealSample lvl ar r ≠ 0 → r.uf2 = 0 := by
  intro lvl hl3 ar
  induction hpair : (cfg.L_f + 1 - lvl, 2 ^ (cfg.desc lvl).a - ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a))
    using WellFounded.induction (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
    generalizing lvl ar with
  | h p ih =>
    intro r hr; unfold idealSample at hr
    by_cases htop : cfg.L_f < lvl
    · simp only [htop, ↓reduceDIte] at hr; rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hr
      rcases hr with ⟨_, _, rfl⟩; rfl
    · simp only [htop, hl3, ↓reduceDIte] at hr; rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hr
      rcases hr with ⟨r1, hr1, hr2⟩
      have h1 := ih _ (by rw [← hpair]; exact Prod.Lex.left _ _ (show cfg.L_f + 1 - (lvl + 1) < cfg.L_f + 1 - lvl by omega))
        (lvl + 1) (by omega) ar rfl r1 ((PMF.mem_support_iff _ _).mp hr1)
      cases hos : r1.ar.oneSlot lvl (towerCoset cfg lvl r1.w) with
      | some _ => rw [hos] at hr2; rw [PMF.mem_support_pure_iff] at hr2; subst hr2; exact h1
      | none =>
        rw [hos] at hr2; dsimp only at hr2
        by_cases hdec : ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a)
        · rw [dite_eq_left hdec, PMF.mem_support_map_iff] at hr2; rcases hr2 with ⟨r2, hr2', rfl⟩
          have hle := oneSlotOcc_le (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)) lvl (2 ^ (cfg.desc lvl).a)
          have h2 := ih _ (by rw [← hpair]; exact Prod.Lex.right _ (show 2 ^ (cfg.desc lvl).a - (r1.ar.setOneSlot lvl (towerCoset cfg lvl r1.w) (some r1.w)).oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) < 2 ^ (cfg.desc lvl).a - ar.oneSlotOcc lvl (2 ^ (cfg.desc lvl).a) by omega))
            lvl hl3 _ rfl r2 ((PMF.mem_support_iff _ _).mp hr2')
          dsimp only; rw [h1, h2]
        · rw [dite_eq_right hdec, PMF.mem_support_pure_iff] at hr2; subst hr2; exact h1

private theorem huf2_sup2 (ar : TowerArenaState cfg.m) (s : IdealRes cfg.m)
    (hs : G.idealSupplyOne 2 ar s ≠ 0) : s.uf2 = 0 := by
  unfold idealSupplyOne at hs; rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hs
  rcases hs with ⟨r, hr, rfl⟩
  have h0 := G.huf2_ge3 3 le_rfl ar r ((PMF.mem_support_iff _ _).mp hr)
  dsimp only; split_ifs <;> exact h0

/-- Reusable 1-FIFO Level-2 supply-push supermartingale step (zero `whnf` blowup on opaque `G_fun`/`Ψ`). -/
private theorem idealSupply2_push_step (S0 : FullSkel cfg) (hS0 : G.fullSkelValid S0)
    (G_fun : (Fin (2 ^ (cfg.desc 2).a) → ℕ) → ℝ)
    (Ψ : TowerArenaState cfg.m → ℝ≥0∞) (B : ℝ) (cExt : ℝ≥0∞)
    (hΨ : ∀ S' : FullSkel cfg, G.fullSkelValid S' →
      (∑' ar', fullArenaPMF S' ar' * Ψ ar') ≤ ENNReal.ofReal (G_fun (fun c => (S'.qs2 c).length)) + cExt)
    (hG_nn : ∀ lens, (∀ c, lens c ≤ cfg.fifoCap) → 0 ≤ G_fun lens)
    (hstep : ∀ p : Fin (2 ^ (cfg.desc 2).a) → ℝ, (∀ c, G.pMin2 c ≤ p c ∧ p c ≤ 1) → (∑ c, p c = 1) →
      (∑ c, p c * G_fun (fun c' => if c' = c then min cfg.fifoCap ((S0.qs2 c).length + 1) else (S0.qs2 c').length)) ≤ B) :
    (∑' ar0, fullArenaPMF S0 ar0 * ∑' s, G.idealSupplyOne 2 ar0 s * Ψ s.ar) ≤ ENNReal.ofReal B + cExt := by
  have hLf4 := G.hValid.hLf4
  suffices h : (∑' ar0, fullArenaPMF S0 ar0 * ∑' s, G.idealSupplyOne 2 ar0 s * ((0 : ℝ≥0∞) * (s.badStore : ℝ≥0∞) + Ψ s.ar)) ≤
      (ENNReal.ofReal B + cExt) + (0 : ℝ≥0∞) * (G.hiBadUnit 3 + G.hiBadRem S0.hi 3 + ENNReal.ofReal (G.K 2 * G.babaiTail 2)) by
    simpa only [zero_mul, zero_add, add_zero] using h
  refine G.idealSupply2_full_eval 0 S0 hS0 Ψ (ENNReal.ofReal B + cExt) ?_
  intro S_hi' hS_hi' p_Z hpZ; simp only [zero_mul, add_zero]
  let p := fun c : Fin (2 ^ (cfg.desc 2).a) => ∑' z, if towerCoset cfg 2 z = c.val then pmfR p_Z z else 0
  have hp_lo : ∀ c, G.pMin2 c ≤ p c ∧ p c ≤ 1 := fun c => ⟨(G.coset2_of_good_bds hpZ c).1, coset_real_le_one G.hValid (l := 2) (by decide) (by omega) p_Z c⟩
  have hp_sum := sum_coset_real_eq_one G.hValid (l := 2) (by decide) (by omega) p_Z
  calc (∑ c : Fin (2 ^ (cfg.desc 2).a), ENNReal.ofReal (p c) * _)
      ≤ ∑ c : Fin (2 ^ (cfg.desc 2).a), ENNReal.ofReal (p c) *
          (ENNReal.ofReal (G_fun (fun c' => if c' = c then min cfg.fifoCap ((S0.qs2 c).length + 1) else (S0.qs2 c').length)) + cExt) := by
        refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ zero_le
        have hSv := G.supply2_push_valid S0 hS0 S_hi' hS_hi' p_Z hpZ c; dsimp only at hSv
        refine (hΨ _ hSv).trans (le_of_eq (congrArg (fun f => ENNReal.ofReal (G_fun f) + cExt) ?_))
        funext c'; by_cases hlt : (S0.qs2 c).length < cfg.fifoCap
        · rw [ite_eq_left hlt]; dsimp only
          by_cases hcc : c' = c
          · subst hcc; rw [Function.update_self, ite_eq_left rfl, List.length_append, List.length_singleton, Nat.min_eq_right (by omega)]
          · rw [Function.update_of_ne hcc, ite_eq_right hcc]
        · rw [ite_eq_right hlt]; dsimp only
          by_cases hcc : c' = c
          · subst hcc; rw [ite_eq_left rfl, Nat.min_eq_left (by have := (hS0.2.1 c').1; omega)]
            have := (hS0.2.1 c').1; omega
          · rw [ite_eq_right hcc]
    _ = ENNReal.ofReal (∑ c, p c * G_fun (fun c' => if c' = c then min cfg.fifoCap ((S0.qs2 c).length + 1) else (S0.qs2 c').length)) + cExt := by
        rw [Finset.sum_congr rfl fun c _ => mul_add _ _ _, Finset.sum_add_distrib, ← Finset.sum_mul, sum_coset_pmfR_eq_one G.hValid (by decide : 1 ≤ 2) (by omega) p_Z, one_mul]
        congr 1; rw [ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg ((G.pMin2_bds c).1.trans (hp_lo c).1) (hG_nn _ fun _ => by split_ifs <;> [exact Nat.min_le_left _ _; exact (hS0.2.1 _).1])]
        exact Finset.sum_congr rfl fun c _ => (ENNReal.ofReal_mul ((G.pMin2_bds c).1.trans (hp_lo c).1)).symm
    _ ≤ ENNReal.ofReal B + cExt := add_le_add_left (ENNReal.ofReal_le_ofReal (hstep p hp_lo hp_sum)) _

/-- Reusable 1-FIFO Level-2 `idealSample 2` potential step (`R2 = K_2^2 < 2`, `lam2 = K_2^2 / 2 < 1`). -/
private theorem idealSample2_pot2_cont (S : FullSkel cfg) (hS : G.fullSkelValid S)
    (Φ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞) (cRem : ℝ≥0∞)
    (hΦ : ∀ (S2 : FullSkel cfg), G.fullSkelValid S2 →
      ∀ (c2 : Fin (2 ^ (cfg.desc 2).a)) (p_W : PMF (Fin cfg.m → ℤ)),
        (∀ w, p_W w ≠ 0 → cfg.lvlMem 2 w) →
        let S_pop : FullSkel cfg := ⟨S2.hi, Function.update S2.qs2 c2 (S2.qs2 c2).tail, S2.os1⟩
        (∑' w, p_W w * ∑' ar', fullArenaPMF S_pop ar' * Φ w ar') ≤ G.pot2 S_pop + cRem) :
    (∑' ar, fullArenaPMF S ar * ∑' r, G.idealSample 2 ar r * ((r.uf2 : ℝ≥0∞) + Φ r.w r.ar)) ≤
      G.pot2 S + cRem + ENNReal.ofReal (G.lam2 ^ cfg.fifoCap) := by
  have hLf4 := G.hValid.hLf4
  have hK2 := G.K2_ge1
  have ⟨hl0, hl1⟩ := G.lam2_bds
  have hR1 : 1 ≤ G.K 2 ^ 2 := one_le_pow₀ hK2
  set lam := G.lam2; set wFac : ℝ := lam / (1 - lam)
  have hwFac0 : 0 < wFac := div_pos hl0 (sub_pos.mpr hl1)
  have hwf_inv : wFac * (1 / lam - 1) = 1 := by dsimp only [wFac]; field_simp [hl0.ne', (sub_pos.mpr hl1).ne']
  let f2 : Fin (2 ^ (cfg.desc 2).a) → ℕ → ℝ := fun c r =>
    lam ^ r + (1 / lam - 1) * (G.K 2 ^ 2 * G.pMin2 c) * (lam ^ r - lam ^ cfg.fifoCap)
  have hf2_nn : ∀ c r, r ≤ cfg.fifoCap → 0 ≤ f2 c r := fun c r hr => by
    have hge := sub_nonneg.mpr (pow_le_pow_of_le_one hl0.le hl1.le hr)
    have hinv := sub_nonneg.mpr ((one_le_div hl0).mpr hl1.le)
    have := (G.pMin2_bds c).1; dsimp only [f2]; positivity
  let G2 : (Fin (2 ^ (cfg.desc 2).a) → ℕ) → ℝ := fun lens => wFac * ∑ c, f2 c (lens c)
  let G1 : (Fin (2 ^ (cfg.desc 2).a) → ℕ) → ℝ := fun lens =>
    wFac * ∑ c, (lam ^ cfg.fifoCap + (1 + 2 * ((1 - lam) * G.pMin2 c)) * (1 - (1 - lam) * G.pMin2 c) * (lam ^ lens c - lam ^ cfg.fifoCap))
  have hG2_nn : ∀ lens, (∀ c, lens c ≤ cfg.fifoCap) → 0 ≤ G2 lens := fun lens hcap =>
    mul_nonneg hwFac0.le (Finset.sum_nonneg fun c _ => hf2_nn c (lens c) (hcap c))
  have hG1_nn : ∀ lens, (∀ c, lens c ≤ cfg.fifoCap) → 0 ≤ G1 lens := fun lens hcap =>
    mul_nonneg hwFac0.le (Finset.sum_nonneg fun c _ => by
      have hge := sub_nonneg.mpr (pow_le_pow_of_le_one hl0.le hl1.le (hcap c))
      have hx1 : (1 - lam) * G.pMin2 c ≤ 1 := (mul_le_of_le_one_right (sub_nonneg.mpr hl1.le) (G.pMin2_bds c).2).trans (by linarith only [hl0])
      have := (G.pMin2_bds c).1; positivity)
  have hpot_add : ∀ (S2 : FullSkel cfg) (c : Fin (2 ^ (cfg.desc 2).a)),
      let S_pop : FullSkel cfg := ⟨S2.hi, Function.update S2.qs2 c (S2.qs2 c).tail, S2.os1⟩
      ((if (S2.qs2 c).length = 0 then (1 : ℝ≥0∞) else 0) + G.pot2 S_pop) =
        ENNReal.ofReal (wFac * (∑ c', lam ^ (S2.qs2 c').length) + lam ^ (S2.qs2 c).length) := fun S2 c => by
    dsimp only; unfold pot2
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun c' : Fin (2 ^ (cfg.desc 2).a) => lam ^ (Function.update S2.qs2 c (S2.qs2 c).tail c').length) (Finset.mem_univ c)
    have hsplit2 := Finset.add_sum_erase Finset.univ (fun c' : Fin (2 ^ (cfg.desc 2).a) => lam ^ (S2.qs2 c').length) (Finset.mem_univ c)
    have heq_er : ∑ c' ∈ Finset.univ.erase c, lam ^ (Function.update S2.qs2 c (S2.qs2 c).tail c').length =
        ∑ c' ∈ Finset.univ.erase c, lam ^ (S2.qs2 c').length :=
      Finset.sum_congr rfl fun c' hc' => by rw [Function.update_of_ne (Finset.mem_erase.mp hc').1]
    cases hq : S2.qs2 c with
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
      have h1m : 1 - G.lam2 ≠ 0 := (sub_pos.mpr hl1).ne'
      dsimp only [wFac, lam]; field_simp [h1m]; ring
  let contDem : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun z ar =>
    let c := towerCoset cfg 2 z
    if hc : c < 2 ^ (cfg.desc 2).a then
      match ar.fifo 2 c with
      | wOld :: rest => Φ (fun j => (z j + wOld j) / 2) (ar.setFifo 2 c rest)
      | [] => 1 + ∑' wOld, G.idealCosetPMF 2 (by decide) (by omega) ⟨c, hc⟩ wOld * Φ (fun j => (z j + wOld j) / 2) ar
    else 1
  let contS2 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar2 => ∑' dem, G.idealSample 3 ar2 dem * contDem dem.w dem.ar
  let contS1 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar1 => ∑' s2, G.idealSupplyOne 2 ar1 s2 * contS2 s2.ar
  have hfold : ∀ ar, (∑' r, G.idealSample 2 ar r * ((r.uf2 : ℝ≥0∞) + Φ r.w r.ar)) = ∑' s1, G.idealSupplyOne 2 ar s1 * contS1 s1.ar := fun ar => by
    rw [G.idealSample2_bind_eq ar]; classical
    trans (∑' r : IdealRes cfg.m, ∑' s1 : IdealRes cfg.m, G.idealSupplyOne 2 ar s1 * (((G.idealSupplyOne 2 s1.ar).bind fun s2 => (G.idealSample 3 s2.ar).bind (G.dem2PMF s1 s2)) r * ((r.uf2 : ℝ≥0∞) + Φ r.w r.ar)))
    · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s1 => mul_assoc _ _ _
    rw [tsum_comm]; refine tsum_congr fun s1 => ?_
    by_cases hs1 : G.idealSupplyOne 2 ar s1 = 0; · simp only [hs1, zero_mul, tsum_zero]
    have hu1 := G.huf2_sup2 ar s1 hs1; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 2 ar s1 * ·) ?_
    trans (∑' r : IdealRes cfg.m, ∑' s2 : IdealRes cfg.m, G.idealSupplyOne 2 s1.ar s2 * (((G.idealSample 3 s2.ar).bind (G.dem2PMF s1 s2)) r * ((r.uf2 : ℝ≥0∞) + Φ r.w r.ar)))
    · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s2 => mul_assoc _ _ _
    rw [tsum_comm]; refine tsum_congr fun s2 => ?_
    by_cases hs2 : G.idealSupplyOne 2 s1.ar s2 = 0; · simp only [hs2, zero_mul, tsum_zero]
    have hu2 := G.huf2_sup2 s1.ar s2 hs2; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 2 s1.ar s2 * ·) ?_
    trans (∑' r : IdealRes cfg.m, ∑' dem : IdealRes cfg.m, G.idealSample 3 s2.ar dem * (G.dem2PMF s1 s2 dem r * ((r.uf2 : ℝ≥0∞) + Φ r.w r.ar)))
    · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun dem => mul_assoc _ _ _
    rw [tsum_comm]; refine tsum_congr fun dem => ?_
    by_cases hdem : G.idealSample 3 s2.ar dem = 0; · simp only [hdem, zero_mul, tsum_zero]
    have hud := G.huf2_ge3 3 le_rfl s2.ar dem hdem; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSample 3 s2.ar dem * ·) ?_
    have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) dem.w
    dsimp only [dem2PMF, contDem]
    cases hq : dem.ar.fifo 2 (towerCoset cfg 2 dem.w) with
    | cons wOld rest =>
      simp only [hc_lt, ↓reduceDIte]; rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul]
      dsimp only; rw [hu1, hu2, hud]; simp only [Nat.add_zero, Nat.cast_zero, zero_add]
    | nil =>
      rw [dite_eq_left hc_lt, dite_eq_left hc_lt]
      let mkR2 : (Fin cfg.m → ℤ) → IdealRes cfg.m := fun wOld =>
        ⟨fun j => (dem.w j + wOld j) / 2, dem.ar, s1.uf2 + s2.uf2 + dem.uf2 + 1,
         s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩
      trans (∑' r : IdealRes cfg.m, ∑' wOld : Fin cfg.m → ℤ, (if r = mkR2 wOld then G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld else 0) * ((r.uf2 : ℝ≥0∞) + Φ r.w r.ar))
      · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      rw [tsum_comm]
      have hin : ∀ wOld : Fin cfg.m → ℤ, (∑' r : IdealRes cfg.m, (if r = mkR2 wOld then G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld else 0) * ((r.uf2 : ℝ≥0∞) + Φ r.w r.ar)) =
          G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld * 1 +
          G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld * Φ (fun j => (dem.w j + wOld j) / 2) dem.ar := fun wOld => by
        rw [tsum_eq_single (mkR2 wOld) (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]
        dsimp only [mkR2]; rw [hu1, hu2, hud]; simp only [Nat.zero_add, Nat.cast_one, mul_add]
      rw [tsum_congr hin, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hfold ar)]
  have hdem : ∀ (S2 : FullSkel cfg), G.fullSkelValid S2 →
      (∑' ar2, fullArenaPMF S2 ar2 * contS2 ar2) ≤ ENNReal.ofReal (G2 (fun c => (S2.qs2 c).length)) + cRem + ENNReal.ofReal (lam ^ cfg.fifoCap) := fun S2 hS2 => by
    suffices h : (∑' ar2, fullArenaPMF S2 ar2 * ∑' dem, G.idealSample 3 ar2 dem * ((0 : ℝ≥0∞) * (dem.badStore : ℝ≥0∞) + contDem dem.w dem.ar)) ≤
        (ENNReal.ofReal (G2 (fun c => (S2.qs2 c).length)) + cRem + ENNReal.ofReal (lam ^ cfg.fifoCap)) +
        (0 : ℝ≥0∞) * (G.hiBadUnit 3 + G.hiBadRem S2.hi 3) by
      simpa only [zero_mul, zero_add, add_zero] using h
    refine G.idealSample3_full_eval 0 S2 hS2 contDem _ ?_
    intro S_hi' hS_hi' p_Z hpZ; simp only [zero_mul, add_zero]
    let S2' : FullSkel cfg := ⟨S_hi', S2.qs2, S2.os1⟩
    have hS2' : G.fullSkelValid S2' := ⟨hS_hi', hS2.2.1, hS2.2.2⟩
    let pd : Fin (2 ^ (cfg.desc 2).a) → ℝ := fun c => ∑' z, if towerCoset cfg 2 z = c.val then pmfR p_Z z else 0
    have hpd_nn : ∀ c, 0 ≤ pd c := fun c => coset_real_nn p_Z c
    have hpd_sum1 : ∑ c, pd c = 1 := sum_coset_real_eq_one G.hValid (by decide) (by omega) p_Z
    have hpd_hi : ∀ c, pd c ≤ G.K 2 ^ 2 * G.pMin2 c := fun c => (G.coset2_of_good_bds hpZ c).2
    have hpart : (∑' z, p_Z z * ∑' ar', fullArenaPMF S2' ar' * contDem z ar') =
        ∑ c2 : Fin (2 ^ (cfg.desc 2).a), ∑' z, (if towerCoset cfg 2 z = c2.val then p_Z z else 0) *
          ∑' ar', fullArenaPMF S2' ar' * contDem z ar' := by
      rw [← ennreal_tsum_sum]; refine tsum_congr fun z => ?_
      have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z
      rw [Finset.sum_eq_single ⟨towerCoset cfg 2 z, hc_lt⟩
        (fun c2 _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm)), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    have hper : ∀ c2 : Fin (2 ^ (cfg.desc 2).a),
        (∑' z, (if towerCoset cfg 2 z = c2.val then p_Z z else 0) * ∑' ar', fullArenaPMF S2' ar' * contDem z ar') ≤
        ENNReal.ofReal (pd c2) * (ENNReal.ofReal (wFac * (∑ c', lam ^ (S2.qs2 c').length) + lam ^ (S2.qs2 c2).length) + cRem) := fun c2 => by
      obtain ⟨hZp2, hcond2⟩ := G.condCoset_isGood (by decide) (by omega) hpZ c2
      rw [tsum_condCoset_eq cfg 2 c2.val p_Z hZp2]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      let pc2 := condCosetPMF cfg 2 c2.val p_Z hZp2
      let p_s2 := match S2'.qs2 c2 with | p :: _ => p | [] => G.idealCosetPMF 2 (by decide) (by omega) c2
      let S_pop2 : FullSkel cfg := ⟨S2'.hi, Function.update S2'.qs2 c2 (S2'.qs2 c2).tail, S2'.os1⟩
      have hbody : ∀ z, pc2 z * ∑' ar', fullArenaPMF S2' ar' * contDem z ar' =
          pc2 z * (if (S2'.qs2 c2).length = 0 then (1 : ℝ≥0∞) else 0) +
          pc2 z * ∑' wOld, p_s2 wOld * ∑' ar', fullArenaPMF S_pop2 ar' * Φ (fun j => (z j + wOld j) / 2) ar' := fun z => by
        by_cases hz : pc2 z = 0; · simp only [hz, zero_mul, add_zero]
        have hzc := (hcond2.1 z hz).2
        rw [← mul_add]; refine congrArg (pc2 z * ·) ?_
        have hpop := pop2_eval G S2' c2 (fun wOld ar' => Φ (fun j => (z j + wOld j) / 2) ar')
        dsimp only at hpop
        have hrew_z : ∀ ar', fullArenaPMF S2' ar' * contDem z ar' =
            fullArenaPMF S2' ar' * (if (S2'.qs2 c2).length = 0 then (1 : ℝ≥0∞) else 0) +
            fullArenaPMF S2' ar' * (match ar'.fifo 2 c2.val with
              | wOld :: rest => Φ (fun j => (z j + wOld j) / 2) (ar'.setFifo 2 c2.val rest)
              | [] => ∑' wOld, p_s2 wOld * Φ (fun j => (z j + wOld j) / 2) ar') := fun ar' => by
          by_cases har' : fullArenaPMF S2' ar' = 0; · simp only [har', zero_mul, add_zero]
          have hlen := (fullArenaPMF_low_props S2' ar' har').1 c2
          dsimp only [contDem]; rw [hzc, dite_eq_left c2.isLt]
          cases hfi : ar'.fifo 2 c2.val with
          | nil =>
            rw [hfi, List.length_nil] at hlen
            have hps_nil : p_s2 = G.idealCosetPMF 2 (by decide) (by omega) c2 := by
              dsimp only [p_s2]; rw [List.eq_nil_of_length_eq_zero hlen.symm]
            dsimp only; rw [ite_eq_left hlen.symm, mul_add, hps_nil]
          | cons _ _ =>
            rw [hfi, List.length_cons] at hlen
            dsimp only; rw [ite_eq_right (by omega : (S2'.qs2 c2).length ≠ 0), mul_zero, zero_add]
        rw [tsum_congr hrew_z, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; exact congrArg (_ + ·) hpop
      rw [tsum_congr hbody, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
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
      rw [hcomb_eq]
      have hpW_supp : ∀ w, combPMF pc2 p_s2 w ≠ 0 → cfg.lvlMem 2 w := fun w hw => by
        unfold combPMF at hw; rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hw
        rcases hw with ⟨z, hz, hw⟩; rw [PMF.mem_support_map_iff] at hw; rcases hw with ⟨wOld, hwOld, rfl⟩
        have hzm := hcond2.1 z ((PMF.mem_support_iff _ _).mp hz)
        have hps2_g : G.IsGoodCosetDist 2 (by decide) (by omega) c2 (G.K 2) p_s2 := by
          dsimp only [p_s2]; cases hq : S2'.qs2 c2 with
          | nil => exact G.idealCosetPMF_isGood (by decide) (by omega) c2 G.K2_ge1
          | cons p rest => exact (hS2'.2.1 c2).2 p (by rw [hq]; exact List.mem_cons_self)
        have hwm := hps2_g.1 wOld ((PMF.mem_support_iff _ _).mp hwOld)
        exact G.comb_lvlMem (by decide : 1 ≤ 2) (by omega) c2 hzm.1 hwm.1 hzm.2 hwm.2
      calc _ ≤ (if (S2'.qs2 c2).length = 0 then (1 : ℝ≥0∞) else 0) + (G.pot2 S_pop2 + cRem) :=
            add_le_add_right (hΦ S2' hS2' c2 (combPMF pc2 p_s2) hpW_supp) _
        _ = ((if (S2'.qs2 c2).length = 0 then (1 : ℝ≥0∞) else 0) + G.pot2 S_pop2) + cRem := by rw [add_assoc]
        _ = ENNReal.ofReal (wFac * (∑ c', lam ^ (S2.qs2 c').length) + lam ^ (S2.qs2 c2).length) + cRem := by rw [hpot_add S2' c2]
    rw [hpart]
    calc (∑ c2 : Fin (2 ^ (cfg.desc 2).a), _)
        ≤ ∑ c2 : Fin (2 ^ (cfg.desc 2).a), ENNReal.ofReal (pd c2) *
            (ENNReal.ofReal (wFac * (∑ c', lam ^ (S2.qs2 c').length) + lam ^ (S2.qs2 c2).length) + cRem) :=
          Finset.sum_le_sum fun c2 _ => hper c2
      _ = ENNReal.ofReal (∑ c2, pd c2 * (wFac * (∑ c', lam ^ (S2.qs2 c').length) + lam ^ (S2.qs2 c2).length)) + cRem := by
          rw [Finset.sum_congr rfl fun c2 _ => mul_add _ _ _, Finset.sum_add_distrib, ← Finset.sum_mul, sum_coset_pmfR_eq_one G.hValid (by decide : 1 ≤ 2) (by omega) p_Z, one_mul]
          refine congrArg (· + cRem) ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun c2 _ => mul_nonneg (hpd_nn c2) (add_nonneg (mul_nonneg hwFac0.le (Finset.sum_nonneg fun _ _ => pow_nonneg hl0.le _)) (pow_nonneg hl0.le _))]
          exact Finset.sum_congr rfl fun c2 _ => (ENNReal.ofReal_mul (hpd_nn c2)).symm
      _ ≤ ENNReal.ofReal (G2 (fun c => (S2.qs2 c).length) + lam ^ cfg.fifoCap) + cRem := by
          refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have hrew_sum : (∑ c2, pd c2 * (wFac * (∑ c', lam ^ (S2.qs2 c').length) + lam ^ (S2.qs2 c2).length)) =
              wFac * (∑ c', lam ^ (S2.qs2 c').length) + (∑ c2, pd c2 * (lam ^ (S2.qs2 c2).length - lam ^ cfg.fifoCap)) + lam ^ cfg.fifoCap := by
            have hpt : ∀ c2, pd c2 * (wFac * (∑ c', lam ^ (S2.qs2 c').length) + lam ^ (S2.qs2 c2).length) =
                (pd c2 * (wFac * (∑ c', lam ^ (S2.qs2 c').length)) + pd c2 * (lam ^ (S2.qs2 c2).length - lam ^ cfg.fifoCap)) + pd c2 * lam ^ cfg.fifoCap := fun _ => by ring
            rw [Finset.sum_congr rfl fun c2 _ => hpt c2, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hpd_sum1, one_mul, one_mul]
          rw [hrew_sum]
          have hle_sum : (∑ c2, pd c2 * (lam ^ (S2.qs2 c2).length - lam ^ cfg.fifoCap)) ≤
              ∑ c2, (G.K 2 ^ 2 * G.pMin2 c2) * (lam ^ (S2.qs2 c2).length - lam ^ cfg.fifoCap) :=
            Finset.sum_le_sum fun c2 _ => mul_le_mul_of_nonneg_right (hpd_hi c2) (sub_nonneg.mpr (pow_le_pow_of_le_one hl0.le hl1.le (hS2.2.1 c2).1))
          have hG2_eq : G2 (fun c => (S2.qs2 c).length) =
              wFac * (∑ c2, lam ^ (S2.qs2 c2).length) + ∑ c2, (G.K 2 ^ 2 * G.pMin2 c2) * (lam ^ (S2.qs2 c2).length - lam ^ cfg.fifoCap) := by
            dsimp only [G2, f2]; rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]; congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c2 _ => ?_
            rw [← mul_assoc, ← mul_assoc, hwf_inv, one_mul]
          linarith only [hle_sum, hG2_eq]
      _ = ENNReal.ofReal (G2 (fun c => (S2.qs2 c).length)) + cRem + ENNReal.ofReal (lam ^ cfg.fifoCap) := by
          rw [ENNReal.ofReal_add (hG2_nn _ fun c => (hS2.2.1 c).1) (pow_nonneg hl0.le _)]; ring
  have h1 : ∀ S1 : FullSkel cfg, G.fullSkelValid S1 →
      (∑' ar1, fullArenaPMF S1 ar1 * contS1 ar1) ≤ ENNReal.ofReal (G1 (fun c => (S1.qs2 c).length)) + (cRem + ENNReal.ofReal (lam ^ cfg.fifoCap)) := fun S1 hS1 => by
    refine G.idealSupply2_push_step S1 hS1 G2 contS2 (G1 (fun c => (S1.qs2 c).length)) (cRem + ENNReal.ofReal (lam ^ cfg.fifoCap))
      (fun S' hS' => by rw [← add_assoc]; exact hdem S' hS') hG2_nn fun p hp hp1 => ?_
    dsimp only [G2, G1]
    have hmul : (∑ c, p c * (wFac * ∑ c', f2 c' (if c' = c then min cfg.fifoCap ((S1.qs2 c).length + 1) else (S1.qs2 c').length))) =
        wFac * ∑ c', ((1 - p c') * f2 c' (S1.qs2 c').length + p c' * f2 c' (min cfg.fifoCap ((S1.qs2 c').length + 1))) := by
      simp_rw [show ∀ c, p c * (wFac * ∑ c', f2 c' (if c' = c then min cfg.fifoCap ((S1.qs2 c).length + 1) else (S1.qs2 c').length)) =
        wFac * (p c * ∑ c', f2 c' (if c' = c then min cfg.fifoCap ((S1.qs2 c).length + 1) else (S1.qs2 c').length)) from fun _ => by ring,
        ← Finset.mul_sum]; exact congrArg (wFac * ·) (sum_push_avg (fun c => (S1.qs2 c).length) f2 p hp1)
    rw [hmul]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) hwFac0.le
    set x := (1 - lam) * G.pMin2 c
    have hx0 : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hl1.le) (G.pMin2_bds c).1
    have hcoeff : (1 / lam - 1) * (G.K 2 ^ 2 * G.pMin2 c) = 2 * x := by dsimp only [x, lam, lam2]; field_simp [(by linarith only [hR1] : G.K 2 ^ 2 ≠ 0)]
    have hfe : ∀ r, f2 c r = lam ^ cfg.fifoCap + (1 + 2 * x) * (lam ^ r - lam ^ cfg.fifoCap) := fun r => by dsimp only [f2]; rw [hcoeff]; ring
    rw [hfe, hfe, show (1 - p c) * (lam ^ cfg.fifoCap + (1 + 2 * x) * (lam ^ (S1.qs2 c).length - lam ^ cfg.fifoCap)) +
        p c * (lam ^ cfg.fifoCap + (1 + 2 * x) * (lam ^ min cfg.fifoCap ((S1.qs2 c).length + 1) - lam ^ cfg.fifoCap)) =
      lam ^ cfg.fifoCap + (1 + 2 * x) * ((1 - p c) * (lam ^ (S1.qs2 c).length - lam ^ cfg.fifoCap) +
        p c * (lam ^ min cfg.fifoCap ((S1.qs2 c).length + 1) - lam ^ cfg.fifoCap)) by ring]
    have hsg := mul_le_mul_of_nonneg_left (supply_g_step hl0 hl1 (G.pMin2_bds c).1 (hp c).1 (hS1.2.1 c).1) (by linarith only [hx0] : 0 ≤ 1 + 2 * x)
    linarith only [hsg]
  refine (G.idealSupply2_push_step S hS G1 contS1 (wFac * ∑ c, lam ^ (S.qs2 c).length) (cRem + ENNReal.ofReal (lam ^ cfg.fifoCap)) h1 hG1_nn fun p hp hp1 => ?_).trans_eq ?_
  · let h1f : Fin (2 ^ (cfg.desc 2).a) → ℕ → ℝ := fun c r =>
      lam ^ cfg.fifoCap + (1 + 2 * ((1 - lam) * G.pMin2 c)) * (1 - (1 - lam) * G.pMin2 c) * (lam ^ r - lam ^ cfg.fifoCap)
    have hmul : (∑ c, p c * (wFac * ∑ c', h1f c' (if c' = c then min cfg.fifoCap ((S.qs2 c).length + 1) else (S.qs2 c').length))) =
        wFac * ∑ c', ((1 - p c') * h1f c' (S.qs2 c').length + p c' * h1f c' (min cfg.fifoCap ((S.qs2 c').length + 1))) := by
      simp_rw [show ∀ c, p c * (wFac * ∑ c', h1f c' (if c' = c then min cfg.fifoCap ((S.qs2 c).length + 1) else (S.qs2 c').length)) =
        wFac * (p c * ∑ c', h1f c' (if c' = c then min cfg.fifoCap ((S.qs2 c).length + 1) else (S.qs2 c').length)) from fun _ => by ring,
        ← Finset.mul_sum]; exact congrArg (wFac * ·) (sum_push_avg (fun c => (S.qs2 c).length) h1f p hp1)
    rw [hmul]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) hwFac0.le
    set x := (1 - lam) * G.pMin2 c
    have hx0 : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hl1.le) (G.pMin2_bds c).1
    have hx1 : x ≤ 1 := (mul_le_of_le_one_right (sub_nonneg.mpr hl1.le) (G.pMin2_bds c).2).trans (by linarith only [hl0])
    dsimp only [h1f]
    rw [show (1 - p c) * (lam ^ cfg.fifoCap + (1 + 2 * x) * (1 - x) * (lam ^ (S.qs2 c).length - lam ^ cfg.fifoCap)) +
        p c * (lam ^ cfg.fifoCap + (1 + 2 * x) * (1 - x) * (lam ^ min cfg.fifoCap ((S.qs2 c).length + 1) - lam ^ cfg.fifoCap)) =
      lam ^ cfg.fifoCap + (1 + 2 * x) * (1 - x) * ((1 - p c) * (lam ^ (S.qs2 c).length - lam ^ cfg.fifoCap) +
        p c * (lam ^ min cfg.fifoCap ((S.qs2 c).length + 1) - lam ^ cfg.fifoCap)) by ring]
    have hsg := mul_le_mul_of_nonneg_left (supply_g_step hl0 hl1 (G.pMin2_bds c).1 (hp c).1 (hS.2.1 c).1) (mul_nonneg (by linarith only [hx0] : 0 ≤ 1 + 2 * x) (sub_nonneg.mpr hx1))
    have hge := sub_nonneg.mpr (pow_le_pow_of_le_one hl0.le hl1.le (hS.2.1 c).1)
    have hpoly : (1 + 2 * x) * (1 - x) * (1 - x) ≤ 1 := by
      have hid : 1 - (1 + 2 * x) * (1 - x) * (1 - x) = x ^ 2 * (3 - 2 * x) := by ring
      linarith only [hid, mul_nonneg (sq_nonneg x) (by linarith only [hx1] : 0 ≤ 3 - 2 * x)]
    have h4 : (1 + 2 * x) * (1 - x) * ((1 - x) * (lam ^ (S.qs2 c).length - lam ^ cfg.fifoCap)) ≤ lam ^ (S.qs2 c).length - lam ^ cfg.fifoCap := by
      calc _ = ((1 + 2 * x) * (1 - x) * (1 - x)) * (lam ^ (S.qs2 c).length - lam ^ cfg.fifoCap) := by ring
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hpoly hge
        _ = _ := one_mul _
    linarith only [hsg, h4]
  · unfold pot2; rw [add_assoc]

/-- Master 1-FIFO Level-2 underflow bound: `E[r.uf2] ≤ ENNReal.ofReal G.uf2Bound`. -/
theorem idealTowerRun_uf2_le :
    (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * (r.uf2 : ℝ≥0∞)) ≤
      ENNReal.ofReal G.uf2Bound := by
  have hLf4 := G.hValid.hLf4
  have hK2 := G.K2_ge1; have hK2p := G.K2_pos
  have ⟨hl0, hl1⟩ := G.lam2_bds
  have hR1 : 1 ≤ G.K 2 ^ 2 := one_le_pow₀ hK2
  have hwFac0 : 0 < G.lam2 / (1 - G.lam2) := div_pos hl0 (sub_pos.mpr hl1)
  -- Step A: `idealLvl1Loop n`
  have hl1_loop : ∀ n (S : FullSkel cfg), G.fullSkelValid S →
      (∑' ar, fullArenaPMF S ar * ∑' r, G.idealLvl1Loop n ar r * (r.uf2 : ℝ≥0∞)) ≤
        G.pot2 S + (n : ℝ≥0∞) * ENNReal.ofReal (G.lam2 ^ cfg.fifoCap) := by
    intro n; induction n with
    | zero =>
      intro S _
      have hrew : ∀ ar, (∑' r, G.idealLvl1Loop 0 ar r * (r.uf2 : ℝ≥0∞)) = 0 := fun ar => by
        unfold idealLvl1Loop; rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul]; simp only [Nat.cast_zero]
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hrew ar)]
      simp only [mul_zero, tsum_zero, zero_le]
    | succ n ih =>
      intro S hS
      let Φ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun w ar1 =>
        let c := towerCoset cfg 1 w
        match ar1.oneSlot 1 c with
        | none => ∑' r2, G.idealLvl1Loop n (ar1.setOneSlot 1 c (some w)) r2 * (r2.uf2 : ℝ≥0∞)
        | some wOld =>
          if isShort (fun j => (w j + wOld j) / 2) then 0
          else ∑' r2, G.idealLvl1Loop n (ar1.setOneSlot 1 c none) r2 * (r2.uf2 : ℝ≥0∞)
      have hfold : ∀ ar, (∑' r, G.idealLvl1Loop (n + 1) ar r * (r.uf2 : ℝ≥0∞)) = ∑' r1, G.idealSample 2 ar r1 * ((r1.uf2 : ℝ≥0∞) + Φ r1.w r1.ar) := fun ar => by
        unfold idealLvl1Loop; classical
        trans (∑' r, ∑' r1, G.idealSample 2 ar r1 * ((match r1.ar.oneSlot 1 (towerCoset cfg 1 r1.w) with
          | none => (G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w))).map fun (r2 : IdealRunRes cfg.m) =>
              (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2,
                r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
          | some wOld => if isShort (fun j => (r1.w j + wOld j) / 2) then
              PMF.pure (⟨true, r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none, r1.uf2, r1.badStore, r1.nCalls⟩ : IdealRunRes cfg.m)
            else (G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none)).map fun (r2 : IdealRunRes cfg.m) =>
              (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)) r * (r.uf2 : ℝ≥0∞)))
        · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun r1 => mul_assoc _ _ _
        rw [tsum_comm]; refine tsum_congr fun r1 => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSample 2 ar r1 * ·) ?_
        dsimp only [Φ]; cases hos : r1.ar.oneSlot 1 (towerCoset cfg 1 r1.w) with
        | none =>
          trans (∑' r, ∑' r2, (if r = (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m) then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 else 0) * (r.uf2 : ℝ≥0∞))
          · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          have hmap_in : ∀ r2 : IdealRunRes cfg.m,
              (∑' r : IdealRunRes cfg.m, (if r = (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
                then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 else 0) * (r.uf2 : ℝ≥0∞)) =
              G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 * (r1.uf2 : ℝ≥0∞) +
              G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 * (r2.uf2 : ℝ≥0∞) := fun r2 => by
            rw [tsum_eq_single (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
              (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]; dsimp only; rw [Nat.cast_add, mul_add]
          rw [tsum_congr hmap_in, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        | some wOld =>
          by_cases hsh : isShort (fun j => (r1.w j + wOld j) / 2) = true
          · simp only [hsh, ↓reduceIte]; rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul, add_zero]
          · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
            trans (∑' r, ∑' r2, (if r = (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m) then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 else 0) * (r.uf2 : ℝ≥0∞))
            · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
            rw [tsum_comm]
            have hmap_in : ∀ r2 : IdealRunRes cfg.m,
                (∑' r : IdealRunRes cfg.m, (if r = (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
                  then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 else 0) * (r.uf2 : ℝ≥0∞)) =
                G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 * (r1.uf2 : ℝ≥0∞) +
                G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 * (r2.uf2 : ℝ≥0∞) := fun r2 => by
              rw [tsum_eq_single (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
                (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]; dsimp only; rw [Nat.cast_add, mul_add]
            rw [tsum_congr hmap_in, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hfold ar)]
      have h := G.idealSample2_pot2_cont S hS Φ ((n : ℝ≥0∞) * ENNReal.ofReal (G.lam2 ^ cfg.fifoCap)) fun S2 hS2 c2 p_W hpW_supp => by
        let S_pop : FullSkel cfg := ⟨S2.hi, Function.update S2.qs2 c2 (S2.qs2 c2).tail, S2.os1⟩
        have hSp := G.pop2_valid S2 hS2 S2.hi hS2.1 c2
        calc (∑' w, p_W w * ∑' ar', fullArenaPMF S_pop ar' * Φ w ar')
            ≤ ∑' w, p_W w * (G.pot2 S_pop + (n : ℝ≥0∞) * ENNReal.ofReal (G.lam2 ^ cfg.fifoCap)) := by
              refine tsum_le_tsum fun w => ?_
              by_cases hw : p_W w = 0; · simp only [hw, zero_mul, le_refl]
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              have hwm := hpW_supp w hw
              have hstep_os1 : ∀ v : Option (Fin cfg.m → ℤ),
                  (∀ u, v = some u → cfg.lvlMem 2 u ∧ towerCoset cfg 1 u = towerCoset cfg 1 w) →
                  (∑' ar', fullArenaPMF S_pop ar' * ∑' r2, G.idealLvl1Loop n (ar'.setOneSlot 1 (towerCoset cfg 1 w) v) r2 * (r2.uf2 : ℝ≥0∞)) ≤
                    G.pot2 S_pop + (n : ℝ≥0∞) * ENNReal.ofReal (G.lam2 ^ cfg.fifoCap) := fun v hv => by
                let Sv : FullSkel cfg := ⟨S_pop.hi, S_pop.qs2, fun c' => if c' = towerCoset cfg 1 w then v else S_pop.os1 c'⟩
                have hSv : G.fullSkelValid Sv :=
                  ⟨hSp.1, hSp.2.1, fun c' u hu => by
                    dsimp only [Sv] at hu; by_cases hc : c' = towerCoset cfg 1 w
                    · rw [ite_eq_left hc] at hu; exact ⟨hc.symm ▸ towerCoset_lt G.hValid (by decide : 1 ≤ 1) (by omega) w, (hv u hu).1, hc.symm ▸ (hv u hu).2⟩
                    · rw [ite_eq_right hc] at hu; exact hSp.2.2 c' u hu⟩
                have hrew_ar : (∑' ar', fullArenaPMF S_pop ar' * ∑' r2, G.idealLvl1Loop n (ar'.setOneSlot 1 (towerCoset cfg 1 w) v) r2 * (r2.uf2 : ℝ≥0∞)) =
                    ∑' ar', fullArenaPMF Sv ar' * ∑' r2, G.idealLvl1Loop n ar' r2 * (r2.uf2 : ℝ≥0∞) := by
                  dsimp only [Sv]; rw [← fullArenaPMF_setOneSlot1 S_pop (towerCoset cfg 1 w) v]; symm; classical
                  let gL := fun ar' => ∑' r2, G.idealLvl1Loop n ar' r2 * (r2.uf2 : ℝ≥0∞)
                  trans (∑' ar', ∑' a, fullArenaPMF S_pop a * ((if ar' = a.setOneSlot 1 (towerCoset cfg 1 w) v then (1 : ℝ≥0∞) else 0) * gL ar'))
                  · exact tsum_congr fun ar' => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]; refine tsum_congr fun a => by by_cases he : ar' = a.setOneSlot 1 (towerCoset cfg 1 w) v <;> simp only [he, ↓reduceIte, one_mul, zero_mul, mul_zero, gL]
                  rw [tsum_comm]; exact tsum_congr fun a => by rw [tsum_eq_single (a.setOneSlot 1 (towerCoset cfg 1 w) v) (fun ar' hne => by rw [ite_eq_right hne, zero_mul, mul_zero]), ite_eq_left rfl, one_mul]
                rw [hrew_ar]; exact ih _ hSv
              cases hos : S_pop.os1 (towerCoset cfg 1 w) with
              | some wOld =>
                by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true
                · have : ∀ ar', fullArenaPMF S_pop ar' * Φ w ar' = 0 := fun ar' => by
                    by_cases har' : fullArenaPMF S_pop ar' = 0; · simp only [har', zero_mul]
                    dsimp only [Φ]; rw [(fullArenaPMF_low_props S_pop ar' har').2, hos]; dsimp only; rw [ite_eq_left hsh, mul_zero]
                  rw [tsum_congr this, tsum_zero]; exact zero_le
                · refine (le_of_eq (tsum_congr fun ar' => ?_)).trans (hstep_os1 none fun _ h => by cases h)
                  by_cases har' : fullArenaPMF S_pop ar' = 0; · simp only [har', zero_mul]
                  dsimp only [Φ]; rw [(fullArenaPMF_low_props S_pop ar' har').2, hos]; dsimp only; rw [ite_eq_right hsh]
              | none =>
                refine (le_of_eq (tsum_congr fun ar' => ?_)).trans (hstep_os1 (some w) fun u hu => by cases hu; exact ⟨hwm, rfl⟩)
                by_cases har' : fullArenaPMF S_pop ar' = 0; · simp only [har', zero_mul]
                dsimp only [Φ]; rw [(fullArenaPMF_low_props S_pop ar' har').2, hos]
          _ = G.pot2 S_pop + (n : ℝ≥0∞) * ENNReal.ofReal (G.lam2 ^ cfg.fifoCap) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      calc _ ≤ G.pot2 S + (n : ℝ≥0∞) * ENNReal.ofReal (G.lam2 ^ cfg.fifoCap) + ENNReal.ofReal (G.lam2 ^ cfg.fifoCap) := h
        _ = G.pot2 S + ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (G.lam2 ^ cfg.fifoCap) := by push_cast; ring
  -- Step B: `idealWarmup 2`
  let p_min2_w : ℝ := G.qMin2 / G.K 2
  let r2 : ℝ := 1 - (1 - G.lam2) * p_min2_w
  have hpm2_0 : 0 < p_min2_w := div_pos G.hqMin2_pos hK2p
  have hpm2_1 : p_min2_w ≤ 1 := by
    have c0 : Fin (2 ^ (cfg.desc 2).a) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
    exact (div_le_one hK2p).mpr ((G.hq2_cos_ge c0).trans ((G.idealCoset_le_one 2 (by decide) (by omega) c0).trans hK2))
  have hr2_0 : 0 ≤ r2 := by dsimp only [r2]; nlinarith only [hl0, hl1, hpm2_0, hpm2_1]
  set D2 : ℕ := cfg.n1Outer * cfg.n1Inner
  let Φ_l1 := fun ar1 => ∑' r1, G.idealLvl1Loop D2 ar1 r1 * (r1.uf2 : ℝ≥0∞)
  have hw2 : ∀ (t : ℕ) (S : FullSkel cfg), G.fullSkelValid S →
      (∑' ar, fullArenaPMF S ar * ∑' w2, G.idealWarmup 2 t ar w2 * ((w2.uf2 : ℝ≥0∞) + Φ_l1 w2.ar)) ≤
        ENNReal.ofReal ((G.lam2 / (1 - G.lam2)) * ∑ c : Fin (2 ^ (cfg.desc 2).a),
          (r2 ^ t * (G.lam2 ^ (S.qs2 c).length - G.lam2 ^ cfg.fifoCap) + G.lam2 ^ cfg.fifoCap)) +
        (D2 : ℝ≥0∞) * ENNReal.ofReal (G.lam2 ^ cfg.fifoCap) := fun t => by
    induction t with
    | zero =>
      intro S hS; unfold idealWarmup
      have hrew : ∀ ar, (∑' w2, PMF.pure (⟨0, ar, 0, 0, 0⟩ : IdealRes cfg.m) w2 * ((w2.uf2 : ℝ≥0∞) + Φ_l1 w2.ar)) = Φ_l1 ar := fun ar => by
        rw [tsum_eq_single _ (fun w2 hw => by rw [PMF.pure_apply_of_ne _ _ hw, zero_mul]), PMF.pure_apply_self, one_mul]; simp only [Nat.cast_zero, zero_add]
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hrew ar)]
      simp only [pow_zero, one_mul, sub_add_cancel]
      exact hl1_loop D2 S hS
    | succ t ih =>
      intro S hS
      let Ψ_t := fun ar1 => ∑' w2, G.idealWarmup 2 t ar1 w2 * ((w2.uf2 : ℝ≥0∞) + Φ_l1 w2.ar)
      have hfold_w : ∀ ar, (∑' w2, G.idealWarmup 2 (t + 1) ar w2 * ((w2.uf2 : ℝ≥0∞) + Φ_l1 w2.ar)) =
          ∑' s, G.idealSupplyOne 2 ar s * Ψ_t s.ar := fun ar => by
        unfold idealWarmup; classical
        trans (∑' w2 : IdealRes cfg.m, ∑' s : IdealRes cfg.m, G.idealSupplyOne 2 ar s *
          (((G.idealWarmup 2 t s.ar).map fun r2 => (⟨r2.w, r2.ar, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ : IdealRes cfg.m)) w2 * ((w2.uf2 : ℝ≥0∞) + Φ_l1 w2.ar)))
        · exact tsum_congr fun w2 => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s => mul_assoc _ _ _
        rw [tsum_comm]; refine tsum_congr fun s => ?_
        by_cases hs : G.idealSupplyOne 2 ar s = 0; · simp only [hs, zero_mul, tsum_zero]
        have hu := G.huf2_sup2 ar s hs
        rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 2 ar s * ·) ?_
        trans (∑' w2 : IdealRes cfg.m, ∑' r2 : IdealRes cfg.m, (if w2 = ⟨r2.w, r2.ar, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ then G.idealWarmup 2 t s.ar r2 else 0) * ((w2.uf2 : ℝ≥0∞) + Φ_l1 w2.ar))
        · exact tsum_congr fun w2 => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]; exact tsum_congr fun r2 => by rw [tsum_eq_single _ (fun w2 hw => by rw [ite_eq_right hw, zero_mul]), ite_eq_left rfl]; dsimp only; rw [hu, Nat.zero_add]
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hfold_w ar)]
      let Gw : (Fin (2 ^ (cfg.desc 2).a) → ℕ) → ℝ := fun lens =>
        (G.lam2 / (1 - G.lam2)) * ∑ c, (r2 ^ t * (G.lam2 ^ lens c - G.lam2 ^ cfg.fifoCap) + G.lam2 ^ cfg.fifoCap)
      have hGw_nn : ∀ lens, (∀ c, lens c ≤ cfg.fifoCap) → 0 ≤ Gw lens := fun lens hlens =>
        mul_nonneg hwFac0.le (Finset.sum_nonneg fun c _ =>
          add_nonneg (mul_nonneg (pow_nonneg hr2_0 t) (sub_nonneg.mpr (pow_le_pow_of_le_one hl0.le hl1.le (hlens c)))) (pow_nonneg hl0.le _))
      refine G.idealSupply2_push_step S hS Gw Ψ_t
        ((G.lam2 / (1 - G.lam2)) * ∑ c, (r2 ^ (t + 1) * (G.lam2 ^ (S.qs2 c).length - G.lam2 ^ cfg.fifoCap) + G.lam2 ^ cfg.fifoCap))
        ((D2 : ℝ≥0∞) * ENNReal.ofReal (G.lam2 ^ cfg.fifoCap)) ih hGw_nn fun p hp hp1 => ?_
      dsimp only [Gw]
      let f_w : Fin (2 ^ (cfg.desc 2).a) → ℕ → ℝ := fun _ r => r2 ^ t * (G.lam2 ^ r - G.lam2 ^ cfg.fifoCap) + G.lam2 ^ cfg.fifoCap
      have hmul : (∑ c, p c * ((G.lam2 / (1 - G.lam2)) * ∑ c', f_w c' (if c' = c then min cfg.fifoCap ((S.qs2 c).length + 1) else (S.qs2 c').length))) =
          (G.lam2 / (1 - G.lam2)) * ∑ c', ((1 - p c') * f_w c' (S.qs2 c').length + p c' * f_w c' (min cfg.fifoCap ((S.qs2 c').length + 1))) := by
        simp_rw [show ∀ c, p c * ((G.lam2 / (1 - G.lam2)) * ∑ c', f_w c' (if c' = c then min cfg.fifoCap ((S.qs2 c).length + 1) else (S.qs2 c').length)) =
          (G.lam2 / (1 - G.lam2)) * (p c * ∑ c', f_w c' (if c' = c then min cfg.fifoCap ((S.qs2 c).length + 1) else (S.qs2 c').length)) from fun _ => by ring,
          ← Finset.mul_sum]; exact congrArg ((G.lam2 / (1 - G.lam2)) * ·) (sum_push_avg (fun c => (S.qs2 c).length) f_w p hp1)
      rw [hmul]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) hwFac0.le
      dsimp only [f_w]
      have hpc_ge : p_min2_w ≤ p c := (div_le_div_of_nonneg_right (G.hq2_cos_ge c) hK2p.le).trans (hp c).1
      rw [show (1 - p c) * (r2 ^ t * (G.lam2 ^ (S.qs2 c).length - G.lam2 ^ cfg.fifoCap) + G.lam2 ^ cfg.fifoCap) +
          p c * (r2 ^ t * (G.lam2 ^ min cfg.fifoCap ((S.qs2 c).length + 1) - G.lam2 ^ cfg.fifoCap) + G.lam2 ^ cfg.fifoCap) =
        r2 ^ t * ((1 - p c) * (G.lam2 ^ (S.qs2 c).length - G.lam2 ^ cfg.fifoCap) + p c * (G.lam2 ^ min cfg.fifoCap ((S.qs2 c).length + 1) - G.lam2 ^ cfg.fifoCap)) + G.lam2 ^ cfg.fifoCap by ring]
      have hmul2 := mul_le_mul_of_nonneg_left (supply_g_step hl0 hl1 hpm2_0.le hpc_ge (hS.2.1 c).1) (pow_nonneg hr2_0 t)
      have hpow : r2 ^ t * (r2 * (G.lam2 ^ (S.qs2 c).length - G.lam2 ^ cfg.fifoCap)) = r2 ^ (t + 1) * (G.lam2 ^ (S.qs2 c).length - G.lam2 ^ cfg.fifoCap) := by rw [pow_succ]; ring
      linarith only [hmul2, hpow]
  -- Combine at `G.fullSkelEmpty` (1-FIFO: `idealTowerRun` = `idealWarmup 2` → `idealLvl1Loop`!)
  have hrun_eq : (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * (r.uf2 : ℝ≥0∞)) =
      ∑' ar, fullArenaPMF G.fullSkelEmpty ar * ∑' w2, G.idealWarmup 2 cfg.warm2 ar w2 * ((w2.uf2 : ℝ≥0∞) + Φ_l1 w2.ar) := by
    rw [G.fullArenaPMF_empty, tsum_eq_single (TowerArenaState.empty cfg.m) (fun ar har => by rw [PMF.pure_apply_of_ne _ _ har, zero_mul]), PMF.pure_apply_self, one_mul]
    unfold idealTowerRun; classical
    trans (∑' r : IdealRunRes cfg.m, ∑' w2 : IdealRes cfg.m, G.idealWarmup 2 cfg.warm2 (TowerArenaState.empty cfg.m) w2 *
      (((G.idealLvl1Loop D2 w2.ar).map fun r1 =>
        (⟨r1.hit, r1.ar, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m)) r * (r.uf2 : ℝ≥0∞)))
    · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun w2 => mul_assoc _ _ _
    rw [tsum_comm]; refine tsum_congr fun w2 => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealWarmup 2 cfg.warm2 _ w2 * ·) ?_
    trans (∑' r : IdealRunRes cfg.m, ∑' r1 : IdealRunRes cfg.m, (if r = (⟨r1.hit, r1.ar, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m) then G.idealLvl1Loop D2 w2.ar r1 else 0) * (r.uf2 : ℝ≥0∞))
    · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    have hin : ∀ r1 : IdealRunRes cfg.m,
        (∑' r : IdealRunRes cfg.m, (if r = (⟨r1.hit, r1.ar, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m) then G.idealLvl1Loop D2 w2.ar r1 else 0) * (r.uf2 : ℝ≥0∞)) =
        G.idealLvl1Loop D2 w2.ar r1 * (w2.uf2 : ℝ≥0∞) + G.idealLvl1Loop D2 w2.ar r1 * (r1.uf2 : ℝ≥0∞) := fun r1 => by
      rw [tsum_eq_single (⟨r1.hit, r1.ar, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m)
        (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]; dsimp only; rw [Nat.cast_add, mul_add]
    rw [tsum_congr hin, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hrun_eq]
  refine (hw2 cfg.warm2 G.fullSkelEmpty G.fullSkelEmpty_valid).trans ?_
  unfold uf2Bound; dsimp only [D2]
  have h1 : (G.lam2 / (1 - G.lam2)) * ∑ c : Fin (2 ^ (cfg.desc 2).a),
        (r2 ^ cfg.warm2 * (G.lam2 ^ (G.fullSkelEmpty.qs2 c).length - G.lam2 ^ cfg.fifoCap) + G.lam2 ^ cfg.fifoCap) ≤
      (G.lam2 / (1 - G.lam2)) * (2 ^ (cfg.desc 2).a : ℝ) * (r2 ^ cfg.warm2 + G.K 2 ^ 2 * G.lam2 ^ cfg.fifoCap) := by
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hwFac0.le
    calc (∑ c : Fin (2 ^ (cfg.desc 2).a), (r2 ^ cfg.warm2 * (G.lam2 ^ (G.fullSkelEmpty.qs2 c).length - G.lam2 ^ cfg.fifoCap) + G.lam2 ^ cfg.fifoCap))
        ≤ ∑ _c : Fin (2 ^ (cfg.desc 2).a), (r2 ^ cfg.warm2 + G.K 2 ^ 2 * G.lam2 ^ cfg.fifoCap) :=
          Finset.sum_le_sum fun c _ => by dsimp only [fullSkelEmpty]; rw [List.length_nil, pow_zero]; nlinarith only [pow_nonneg hr2_0 cfg.warm2, pow_nonneg hl0.le cfg.fifoCap, hR1]
      _ = (2 ^ (cfg.desc 2).a : ℝ) * (r2 ^ cfg.warm2 + G.K 2 ^ 2 * G.lam2 ^ cfg.fifoCap) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; rfl
  refine (add_le_add (ENNReal.ofReal_le_ofReal h1) le_rfl).trans (le_of_eq ?_)
  have hnn1 : 0 ≤ (G.lam2 / (1 - G.lam2)) * (2 ^ (cfg.desc 2).a : ℝ) * (r2 ^ cfg.warm2 + G.K 2 ^ 2 * G.lam2 ^ cfg.fifoCap) := by positivity
  have hnn2 : 0 ≤ (D2 : ℝ) * G.lam2 ^ cfg.fifoCap := by positivity
  rw [← ENNReal.ofReal_natCast D2, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add hnn1 hnn2]
  rfl

end GoodTowerData
end Submission.Tower
