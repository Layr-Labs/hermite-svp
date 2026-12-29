import Submission.Tower.TowerTrialStep

/-!
# Level-2 Supply & Demand Evaluation Lemmas (`TowerTrialLvl2`)

Proves `idealSupply2_eval_cont` and `idealSample2_uncond_eval` on top of `TowerTrialStep`.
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

/-- Exact `idealSupplyOne 2` evaluation when the continuation `F` depends only on `FullSkel` validity & `qs2` lengths. -/
theorem idealSupply2_eval_cont (S : FullSkel cfg) (hS : G.fullSkelValid S)
    (Φ : TowerArenaState cfg.m → ℝ≥0∞) (B : (Fin (2 ^ (cfg.desc 2).a) → ℕ) → ℝ≥0∞) (C : ℝ≥0∞)
    (hΦ : ∀ S' : FullSkel cfg, G.fullSkelValid S' →
      (∑' ar', fullArenaPMF S' ar' * Φ ar') ≤ B (fun c => (S'.qs2 c).length))
    (hB : ∀ (p_Z : PMF (Fin cfg.m → ℤ)),
      G.IsGoodLvlDist 2 (G.K 3 ^ 3 * G.f3) p_Z →
      (∀ z : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w},
        (1 / (G.K 3 ^ 2 * G.f3)) * (gaussianRho (G.s 2) (G.emb z.val) / G.Z 2) ≤ pmfR p_Z z.val ∧
        pmfR p_Z z.val ≤ (G.K 3 ^ 2 * G.f3) * (gaussianRho (G.s 2) (G.emb z.val) / G.Z 2)) →
      let q_fifo3 : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w} → ℝ := fun z =>
        (gaussianRho (G.s 2) (G.emb z.val) / G.Z 3) *
        ∑ c : Fin (2 ^ (cfg.desc 3).a),
          (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w},
            gaussianRho (G.s 2) (G.emb (fun j => G.rep 3 (by decide) (by have := G.hValid.hLf4; omega) c j + 2 * u.val j) - G.emb z.val)) /
          (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w},
            gaussianRho (G.s 3) (G.emb (fun j => G.rep 3 (by decide) (by have := G.hValid.hLf4; omega) c j + 2 * u.val j)))
      (∀ z : {w : Fin cfg.m → ℤ // cfg.lvlMem 3 w},
        (1 / G.K 3 ^ 2) * q_fifo3 z ≤ pmfR p_Z z.val ∧ pmfR p_Z z.val ≤ G.K 3 ^ 2 * q_fifo3 z) →
      (∑ c2 : Fin (2 ^ (cfg.desc 2).a),
        ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c2.val then pmfR p_Z z else 0) *
          B (fun c' => if c' = c2 then min cfg.fifoCap ((S.qs2 c2).length + 1) else (S.qs2 c').length)) ≤ C) :
    (∑' ar, fullArenaPMF S ar * ∑' r, G.idealSupplyOne 2 ar r * Φ r.ar) ≤ C := by
  have hLf4 := G.hValid.hLf4
  let ψ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun z ar =>
    let c := towerCoset cfg 2 z
    if (ar.fifo 2 c).length < cfg.fifoCap then Φ (ar.setFifo 2 c (ar.fifo 2 c ++ [z])) else Φ ar
  have hrew : ∀ ar, (∑' r, G.idealSupplyOne 2 ar r * Φ r.ar) =
      ∑' r1, G.idealSample 3 ar r1 * ((0 : ℝ≥0∞) * (r1.badStore : ℝ≥0∞) + (0 : ℝ≥0∞) * (r1.uf3 : ℝ≥0∞) + ψ r1.w r1.ar) := fun ar => by
    unfold idealSupplyOne; classical
    trans (∑' r, ∑' r1, G.idealSample 3 ar r1 *
        ((if r = (if (r1.ar.fifo 2 (towerCoset cfg 2 r1.w)).length < cfg.fifoCap then
            ⟨r1.w, r1.ar.setFifo 2 (towerCoset cfg 2 r1.w) (r1.ar.fifo 2 (towerCoset cfg 2 r1.w) ++ [r1.w]),
             r1.uf3, r1.uf2, r1.badStore + (if towerStoreCheck cfg 2 r1.w then 0 else 1), r1.nCalls⟩
          else r1) then (1 : ℝ≥0∞) else 0) * Φ r.ar))
    · exact tsum_congr fun r => by
        rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun r1 => ?_; dsimp only
        by_cases h : r = (if (r1.ar.fifo 2 (towerCoset cfg 2 r1.w)).length < cfg.fifoCap then
            ⟨r1.w, r1.ar.setFifo 2 (towerCoset cfg 2 r1.w) (r1.ar.fifo 2 (towerCoset cfg 2 r1.w) ++ [r1.w]),
             r1.uf3, r1.uf2, r1.badStore + (if towerStoreCheck cfg 2 r1.w then 0 else 1), r1.nCalls⟩
          else r1)
        · rw [ite_eq_left h, ite_eq_left h, one_mul]
        · rw [ite_eq_right h, ite_eq_right h, zero_mul, mul_zero]
    rw [tsum_comm]; refine tsum_congr fun r1 => ?_
    rw [tsum_eq_single _ (fun r hr => by rw [ite_eq_right hr, zero_mul, mul_zero]), ite_eq_left rfl, one_mul]
    simp only [zero_mul, zero_add]; dsimp only [ψ]; split_ifs <;> rfl
  rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hrew ar)]
  suffices h : (∑' ar, fullArenaPMF S ar * ∑' r1, G.idealSample 3 ar r1 *
        ((0 : ℝ≥0∞) * (r1.badStore : ℝ≥0∞) + (0 : ℝ≥0∞) * (r1.uf3 : ℝ≥0∞) + ψ r1.w r1.ar)) ≤
      C + (0 : ℝ≥0∞) * (3 * G.hiBadUnit 4 + 2 * ENNReal.ofReal (G.K 3 * G.babaiTail 3) + G.hiBadRem S.hi 4) by
    simpa only [zero_mul, add_zero] using h
  refine G.idealSample3_full_eval_uf 0 0 S hS ψ C ?_
  intro S2 hS2 hqs2 hos1 S_hi' hS_hi' p_d hp_d
  dsimp only; simp only [zero_mul]
  let p_s3 : Fin (2 ^ (cfg.desc 3).a) → PMF (Fin cfg.m → ℤ) := fun c3 =>
    match S2.qs3 c3 with | p :: _ => p | [] => G.idealCosetPMF 3 (by decide) (by omega) c3
  have hps3_good : ∀ c3, G.IsGoodCosetDist 3 (by decide) (by omega) c3 (G.K 3) (p_s3 c3) := fun c3 => by
    dsimp only [p_s3]; cases hq : S2.qs3 c3 with
    | nil => exact G.idealCosetPMF_isGood (by decide) (by omega) c3 G.K3_ge1
    | cons p rest => exact (hS2.2.1 c3).2 p (by rw [hq]; exact List.mem_cons_self)
  let p_Z : PMF (Fin cfg.m → ℤ) := p_d.bind fun w =>
    let c3 := towerCoset cfg 3 w
    if hc : c3 < 2 ^ (cfg.desc 3).a then (p_s3 ⟨c3, hc⟩).map fun wOld j => (w j + wOld j) / 2
    else PMF.pure 0
  obtain ⟨hpZ_good, hpZ_qf, hpZ_pt⟩ := G.fifo3_uncond_bounds hp_d p_s3 hps3_good
  have hpop_valid : ∀ c3 : Fin (2 ^ (cfg.desc 3).a),
      G.fullSkelValid ⟨S_hi', Function.update S2.qs3 c3 (S2.qs3 c3).tail, S2.qs2, S2.os1⟩ := fun c3 => by
    refine ⟨hS_hi', fun c' => ?_, hS2.2.2.1, hS2.2.2.2⟩
    by_cases hc : c' = c3
    · subst hc; dsimp only; rw [Function.update_self]
      cases hq : S2.qs3 c' with
      | nil => rw [List.tail_nil]; exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
      | cons p rest =>
        rw [List.tail_cons]; have ⟨hl, hp⟩ := hS2.2.1 c'; rw [hq] at hl hp
        exact ⟨by simp only [List.length_cons] at hl; omega, fun x hx => hp x (List.mem_cons_of_mem p hx)⟩
    · dsimp only; rw [Function.update_of_ne hc]; exact hS2.2.1 c'
  have hterm : ∀ c3 : Fin (2 ^ (cfg.desc 3).a),
      ENNReal.ofReal (∑' w, if towerCoset cfg 3 w = c3.val then pmfR p_d w else 0) *
        (let Zp := ∑' w, if towerCoset cfg 3 w = c3.val then pmfR p_d w else 0
         let pc := if h : 0 < Zp then condCosetPMF cfg 3 c3.val p_d h else G.idealCosetPMF 3 (by decide) (by omega) c3
         let S_pop : FullSkel cfg := ⟨S_hi', Function.update S2.qs3 c3 (S2.qs3 c3).tail, S2.qs2, S2.os1⟩
         ∑' z, combPMF pc (p_s3 c3) z * ∑' ar', fullArenaPMF S_pop ar' * ψ z ar') ≤
      ∑ c2 : Fin (2 ^ (cfg.desc 2).a),
        (∑' w, (if towerCoset cfg 3 w = c3.val then p_d w else 0) *
          ∑' z, (if towerCoset cfg 2 z = c2.val then ((p_s3 c3).map fun wOld j => (w j + wOld j) / 2) z else 0)) *
        B (fun c' => if c' = c2 then min cfg.fifoCap ((S.qs2 c2).length + 1) else (S.qs2 c').length) := fun c3 => by
    obtain ⟨hZp_pos, hpc3_good⟩ := G.condCoset_isGood (by decide) (by omega) hp_d c3
    set Zp := ∑' w, if towerCoset cfg 3 w = c3.val then pmfR p_d w else 0
    set pc3 := condCosetPMF cfg 3 c3.val p_d hZp_pos
    set p_Zc := combPMF pc3 (p_s3 c3)
    set S_pop : FullSkel cfg := ⟨S_hi', Function.update S2.qs3 c3 (S2.qs3 c3).tail, S2.qs2, S2.os1⟩
    have hpZc_good : G.IsGoodLvlDist 2 G.K2_fc p_Zc := by
      have h := G.combPMF_isGood (by decide : 3 ≤ 3) (by omega) c3 hpc3_good (hps3_good c3)
      rwa [← G.hK2fc_def] at h
    dsimp only; rw [dite_eq_left hZp_pos]
    have hpart2 : (∑' z, p_Zc z * ∑' ar', fullArenaPMF S_pop ar' * ψ z ar') =
        ∑ c2 : Fin (2 ^ (cfg.desc 2).a), ∑' z, (if towerCoset cfg 2 z = c2.val then p_Zc z else 0) *
          ∑' ar', fullArenaPMF S_pop ar' * ψ z ar' := by
      rw [← ennreal_tsum_sum]; refine tsum_congr fun z => ?_
      have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z
      rw [Finset.sum_eq_single ⟨towerCoset cfg 2 z, hc_lt⟩
        (fun c2 _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm)), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    rw [hpart2, Finset.mul_sum]
    refine Finset.sum_le_sum fun c2 _ => ?_
    obtain ⟨hZp2_pos, hcond2_good⟩ := G.condCoset_isGood (by decide) (by omega) hpZc_good c2
    rw [tsum_condCoset_eq cfg 2 c2.val p_Zc hZp2_pos]
    set pc2 := condCosetPMF cfg 2 c2.val p_Zc hZp2_pos
    have hstep2 : (∑' z, pc2 z * ∑' ar', fullArenaPMF S_pop ar' * ψ z ar') =
        ∑' ar', fullArenaPMF (if (S_pop.qs2 c2).length < cfg.fifoCap then
          ⟨S_pop.hi, S_pop.qs3, Function.update S_pop.qs2 c2 (S_pop.qs2 c2 ++ [pc2]), S_pop.os1⟩ else S_pop) ar' * Φ ar' := by
      rw [← push2_eval S_pop c2 pc2 Φ]
      refine tsum_congr fun z => ?_
      by_cases hz : pc2 z = 0
      · simp only [hz, zero_mul]
      · have hzc := (hcond2_good.1 z hz).2
        refine congrArg (pc2 z * ·) (tsum_congr fun ar' => ?_)
        dsimp only [ψ]; rw [hzc]
    rw [hstep2]
    set S_new : FullSkel cfg :=
      if (S_pop.qs2 c2).length < cfg.fifoCap then
        ⟨S_pop.hi, S_pop.qs3, Function.update S_pop.qs2 c2 (S_pop.qs2 c2 ++ [pc2]), S_pop.os1⟩ else S_pop
    have hSnew_valid : G.fullSkelValid S_new := by
      have h := G.supply2_push_valid S_pop (hpop_valid c3) p_Zc hpZc_good c2
      dsimp only at h; rwa [dite_eq_left hZp2_pos] at h
    have hlen_new : (fun c' => (S_new.qs2 c').length) =
        fun c' => if c' = c2 then min cfg.fifoCap ((S.qs2 c2).length + 1) else (S.qs2 c').length := by
      funext c'; have hcap := (hS.2.2.1 c2).1
      dsimp only [S_new]; by_cases hlt : (S.qs2 c2).length < cfg.fifoCap
      · have hlt' : (S_pop.qs2 c2).length < cfg.fifoCap := by dsimp only [S_pop]; rwa [hqs2]
        rw [ite_eq_left hlt']; dsimp only [S_pop]; rw [hqs2]
        by_cases hc : c' = c2
        · subst hc; rw [Function.update_self, List.length_append, List.length_singleton, ite_eq_left rfl, Nat.min_eq_right (by omega)]
        · rw [Function.update_of_ne hc, ite_eq_right hc]
      · have hlt' : ¬((S_pop.qs2 c2).length < cfg.fifoCap) := by dsimp only [S_pop]; rwa [hqs2]
        rw [ite_eq_right hlt']; dsimp only [S_pop]; rw [hqs2]
        by_cases hc : c' = c2
        · subst hc; rw [ite_eq_left rfl, Nat.min_eq_left (by omega : cfg.fifoCap ≤ (S.qs2 c').length + 1)]
          exact le_antisymm hcap (Nat.le_of_not_lt (by simpa only [S_pop, hqs2] using hlt'))
        · rw [ite_eq_right hc]
    have hprob_eq : ENNReal.ofReal Zp * ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c2.val then pmfR p_Zc z else 0) =
        ∑' w, (if towerCoset cfg 3 w = c3.val then p_d w else 0) *
          ∑' z, if towerCoset cfg 2 z = c2.val then ((p_s3 c3).map fun wOld j => (w j + wOld j) / 2) z else 0 := by
      have hz2 : ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c2.val then pmfR p_Zc z else 0) =
          ∑' z, if towerCoset cfg 2 z = c2.val then p_Zc z else 0 := by
        have hs : Summable (fun z => if towerCoset cfg 2 z = c2.val then pmfR p_Zc z else 0) :=
          (pmfR_summable p_Zc).of_nonneg_of_le (fun z => by split_ifs <;> [exact pmfR_nonneg p_Zc z; exact le_rfl])
            (fun z => by split_ifs <;> [exact le_rfl; exact pmfR_nonneg p_Zc z])
        rw [ENNReal.ofReal_tsum_of_nonneg (fun z => by split_ifs <;> [exact pmfR_nonneg p_Zc z; exact le_rfl]) hs]
        exact tsum_congr fun z => by split_ifs <;> [exact pmfR_ofReal p_Zc z; exact ENNReal.ofReal_zero]
      rw [hz2]
      have hcomb_eq : (∑' z, if towerCoset cfg 2 z = c2.val then p_Zc z else 0) =
          ∑' w, pc3 w * ∑' z, if towerCoset cfg 2 z = c2.val then ((p_s3 c3).map fun wOld j => (w j + wOld j) / 2) z else 0 := by
        dsimp only [p_Zc]; unfold combPMF
        trans (∑' z, ∑' w, pc3 w * if towerCoset cfg 2 z = c2.val then ((p_s3 c3).map fun wOld j => (w j + wOld j) / 2) z else 0)
        · refine tsum_congr fun z => ?_; by_cases hzc : towerCoset cfg 2 z = c2.val
          · rw [ite_eq_left hzc, PMF.bind_apply]; exact tsum_congr fun w => by rw [ite_eq_left hzc]
          · simp only [hzc, ↓reduceIte, mul_zero, tsum_zero]
        rw [tsum_comm]; exact tsum_congr fun w => ENNReal.tsum_mul_left
      rw [hcomb_eq, tsum_condCoset_eq cfg 3 c3.val p_d hZp_pos]
    rw [← mul_assoc, hprob_eq]
    exact mul_le_mul_of_nonneg_left (by rw [← hlen_new]; exact hΦ S_new hSnew_valid) zero_le
  calc (∑ c3 : Fin (2 ^ (cfg.desc 3).a), ENNReal.ofReal _ * _)
      ≤ ∑ c3 : Fin (2 ^ (cfg.desc 3).a), ∑ c2 : Fin (2 ^ (cfg.desc 2).a), _ := by
        refine Finset.sum_le_sum fun c3 _ => ?_; simp only [ite_self, zero_add]; exact hterm c3
    _ = ∑ c2 : Fin (2 ^ (cfg.desc 2).a), (∑ c3 : Fin (2 ^ (cfg.desc 3).a), ∑' w,
          (if towerCoset cfg 3 w = c3.val then p_d w else 0) *
            ∑' z, if towerCoset cfg 2 z = c2.val then ((p_s3 c3).map fun wOld j => (w j + wOld j) / 2) z else 0) *
          B (fun c' => if c' = c2 then min cfg.fifoCap ((S.qs2 c2).length + 1) else (S.qs2 c').length) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c2 _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ c2 : Fin (2 ^ (cfg.desc 2).a), ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c2.val then pmfR p_Z z else 0) *
          B (fun c' => if c' = c2 then min cfg.fifoCap ((S.qs2 c2).length + 1) else (S.qs2 c').length) := by
        refine Finset.sum_congr rfl fun c2 _ => congrArg (· * _) ?_
        have hz2 : ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c2.val then pmfR p_Z z else 0) =
            ∑' z, if towerCoset cfg 2 z = c2.val then p_Z z else 0 := by
          have hs : Summable (fun z => if towerCoset cfg 2 z = c2.val then pmfR p_Z z else 0) :=
            (pmfR_summable p_Z).of_nonneg_of_le (fun z => by split_ifs <;> [exact pmfR_nonneg p_Z z; exact le_rfl])
              (fun z => by split_ifs <;> [exact le_rfl; exact pmfR_nonneg p_Z z])
          rw [ENNReal.ofReal_tsum_of_nonneg (fun z => by split_ifs <;> [exact pmfR_nonneg p_Z z; exact le_rfl]) hs]
          exact tsum_congr fun z => by split_ifs <;> [exact pmfR_ofReal p_Z z; exact ENNReal.ofReal_zero]
        rw [hz2, ← ennreal_tsum_sum]
        trans (∑' w, p_d w * ∑' z, if towerCoset cfg 2 z = c2.val then
            (if hc : towerCoset cfg 3 w < 2 ^ (cfg.desc 3).a then (p_s3 ⟨towerCoset cfg 3 w, hc⟩).map fun wOld j => (w j + wOld j) / 2 else PMF.pure 0) z else 0)
        · refine tsum_congr fun w => ?_
          have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 3) (by omega) w
          rw [Finset.sum_eq_single ⟨towerCoset cfg 3 w, hc_lt⟩
            (fun c3 _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm)), zero_mul])
            (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, dite_eq_left hc_lt]
        · symm
          trans (∑' z, ∑' w, p_d w * if towerCoset cfg 2 z = c2.val then
              (if hc : towerCoset cfg 3 w < 2 ^ (cfg.desc 3).a then (p_s3 ⟨towerCoset cfg 3 w, hc⟩).map fun wOld j => (w j + wOld j) / 2 else PMF.pure 0) z else 0)
          · refine tsum_congr fun z => ?_; by_cases hzc : towerCoset cfg 2 z = c2.val
            · rw [ite_eq_left hzc, PMF.bind_apply]; exact tsum_congr fun w => by rw [ite_eq_left hzc]
            · simp only [hzc, ↓reduceIte, mul_zero, tsum_zero]
          rw [tsum_comm]; exact tsum_congr fun w => ENNReal.tsum_mul_left
    _ ≤ C + 0 := by rw [add_zero]; exact hB p_Z hpZ_good hpZ_pt hpZ_qf

/-- Level-2 `idealSample 2` unconditioned evaluation (for `miss` & `badStore` via `fifo2_uncond_bounds`). -/
theorem idealSample2_uncond_eval (S : FullSkel cfg) (hS : G.fullSkelValid S)
    (Ψ : (Fin cfg.m → ℤ) → ℝ≥0∞) (B : ℝ≥0∞)
    (hB : ∀ (p_W : PMF (Fin cfg.m → ℤ)),
      (∀ w, p_W w ≠ 0 → cfg.lvlMem 2 w) →
      (∃ a_t b_t : ℝ, 0 < a_t ∧ a_t ≤ 1 ∧ 1 ≤ b_t ∧ 1 / G.alpha ≤ a_t ∧ b_t ≤ G.K_span * a_t ∧
        ∀ w : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w},
          a_t * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1) ≤ pmfR p_W w.val ∧
          pmfR p_W w.val ≤ b_t * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1)) →
      (∑' w, p_W w * Ψ w) ≤ B) :
    (∑' ar, fullArenaPMF S ar * ∑' r, G.idealSample 2 ar r * Ψ r.w) ≤ B := by
  have hLf4 := G.hValid.hLf4
  let contDem : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun z ar =>
    let c := towerCoset cfg 2 z
    if hc : c < 2 ^ (cfg.desc 2).a then
      match ar.fifo 2 c with
      | wOld :: _ => Ψ (fun j => (z j + wOld j) / 2)
      | [] => ∑' wOld, G.idealCosetPMF 2 (by decide) (by omega) ⟨c, hc⟩ wOld * Ψ (fun j => (z j + wOld j) / 2)
    else Ψ 0
  let contS2 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar2 => ∑' dem, G.idealSample 3 ar2 dem * contDem dem.w dem.ar
  let contS1 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar1 => ∑' s2, G.idealSupplyOne 2 ar1 s2 * contS2 s2.ar
  have hfold : ∀ ar, (∑' r, G.idealSample 2 ar r * Ψ r.w) = ∑' s1, G.idealSupplyOne 2 ar s1 * contS1 s1.ar := fun ar => by
    have hdef : G.idealSample 2 ar =
        (G.idealSupplyOne 2 ar).bind fun s1 =>
          (G.idealSupplyOne 2 s1.ar).bind fun s2 =>
            (G.idealSample 3 s2.ar).bind fun dem =>
              let c := towerCoset cfg 2 dem.w
              match dem.ar.fifo 2 c with
              | wOld :: rest => PMF.pure ⟨fun j => (dem.w j + wOld j) / 2, dem.ar.setFifo 2 c rest,
                  s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2,
                  s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩
              | [] =>
                if hc : c < 2 ^ (cfg.desc 2).a then
                  (G.idealCosetPMF 2 (by decide) (by omega) ⟨c, hc⟩).map fun wOld =>
                    ⟨fun j => (dem.w j + wOld j) / 2, dem.ar,
                     s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2 + 1,
                     s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩
                else PMF.pure ⟨0, dem.ar, s1.uf3 + s2.uf3 + dem.uf3 + 1, s1.uf2 + s2.uf2 + dem.uf2 + 1,
                  s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ := by
      conv_lhs => unfold idealSample
      rw [dite_eq_right (by omega : ¬cfg.L_f < 2), dite_eq_right (by decide : ¬(4 ≤ 2))]
      have hdem_eq : ∀ (s1 s2 dem : IdealRes cfg.m),
          (match dem.ar.fifo 2 (towerCoset cfg 2 dem.w) with
           | wOld :: rest => PMF.pure (⟨fun j => (dem.w j + wOld j) / 2, dem.ar.setFifo 2 (towerCoset cfg 2 dem.w) rest,
               s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2,
               s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
           | [] => if hl : 1 ≤ 2 ∧ towerCoset cfg 2 dem.w < 2 ^ (cfg.desc 2).a then
               (G.idealCosetPMF 2 hl.1 (by omega) ⟨towerCoset cfg 2 dem.w, hl.2⟩).map fun (wOld : Fin cfg.m → ℤ) =>
                 (⟨fun j => (dem.w j + wOld j) / 2, dem.ar,
                  s1.uf3 + s2.uf3 + dem.uf3 + (if (2 : ℕ) = 3 then 1 else 0),
                  s1.uf2 + s2.uf2 + dem.uf2 + (if (2 : ℕ) = 2 then 1 else 0),
                  s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
             else PMF.pure (⟨0, dem.ar, s1.uf3 + s2.uf3 + dem.uf3 + 1, s1.uf2 + s2.uf2 + dem.uf2 + 1,
               s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)) =
          (match dem.ar.fifo 2 (towerCoset cfg 2 dem.w) with
           | wOld :: rest => PMF.pure (⟨fun j => (dem.w j + wOld j) / 2, dem.ar.setFifo 2 (towerCoset cfg 2 dem.w) rest,
               s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2,
               s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
           | [] => if hc : towerCoset cfg 2 dem.w < 2 ^ (cfg.desc 2).a then
               (G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc⟩).map fun (wOld : Fin cfg.m → ℤ) =>
                 (⟨fun j => (dem.w j + wOld j) / 2, dem.ar,
                  s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2 + 1,
                  s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)
             else PMF.pure (⟨0, dem.ar, s1.uf3 + s2.uf3 + dem.uf3 + 1, s1.uf2 + s2.uf2 + dem.uf2 + 1,
               s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m)) := fun s1 s2 dem => by
        cases dem.ar.fifo 2 (towerCoset cfg 2 dem.w) with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          by_cases hc : towerCoset cfg 2 dem.w < 2 ^ (cfg.desc 2).a
          · rw [dite_eq_left ⟨by decide, hc⟩, dite_eq_left hc]
            simp only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, Nat.add_zero]
          · rw [dite_eq_right (fun h => hc h.2), dite_eq_right hc]
      exact congrArg (PMF.bind (G.idealSupplyOne 2 ar)) (funext fun s1 =>
        congrArg (PMF.bind (G.idealSupplyOne 2 s1.ar)) (funext fun s2 =>
          congrArg (PMF.bind (G.idealSample 3 s2.ar)) (funext (hdem_eq s1 s2))))
    rw [hdef]; classical
    trans (∑' r : IdealRes cfg.m, ∑' s1 : IdealRes cfg.m, G.idealSupplyOne 2 ar s1 *
        (((G.idealSupplyOne 2 s1.ar).bind fun s2 =>
          (G.idealSample 3 s2.ar).bind fun dem =>
            let c := towerCoset cfg 2 dem.w
            match dem.ar.fifo 2 c with
            | wOld :: rest => PMF.pure ⟨fun j => (dem.w j + wOld j) / 2, dem.ar.setFifo 2 c rest,
                s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2,
                s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩
            | [] => if hc : c < 2 ^ (cfg.desc 2).a then
                (G.idealCosetPMF 2 (by decide) (by omega) ⟨c, hc⟩).map fun wOld =>
                  ⟨fun j => (dem.w j + wOld j) / 2, dem.ar,
                   s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2 + 1,
                   s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩
              else PMF.pure ⟨0, dem.ar, s1.uf3 + s2.uf3 + dem.uf3 + 1, s1.uf2 + s2.uf2 + dem.uf2 + 1,
                s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩) r * Ψ r.w))
    · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s1 => mul_assoc _ _ _
    rw [tsum_comm]; refine tsum_congr fun s1 => ?_
    rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 2 ar s1 * ·) ?_
    let d2 := fun (s2 dem : IdealRes cfg.m) =>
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
    trans (∑' r : IdealRes cfg.m, ∑' s2 : IdealRes cfg.m, G.idealSupplyOne 2 s1.ar s2 * (((G.idealSample 3 s2.ar).bind (d2 s2)) r * Ψ r.w))
    · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s2 => mul_assoc _ _ _
    rw [tsum_comm]; refine tsum_congr fun s2 => ?_
    rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 2 s1.ar s2 * ·) ?_
    trans (∑' r : IdealRes cfg.m, ∑' dem : IdealRes cfg.m, G.idealSample 3 s2.ar dem * (d2 s2 dem r * Ψ r.w))
    · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun dem => mul_assoc _ _ _
    rw [tsum_comm]; refine tsum_congr fun dem => ?_
    rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSample 3 s2.ar dem * ·) ?_
    have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) dem.w
    dsimp only [d2, contDem]
    cases hq : dem.ar.fifo 2 (towerCoset cfg 2 dem.w) with
    | cons wOld rest =>
      simp only [hc_lt, ↓reduceDIte]
      rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul]
    | nil =>
      rw [dite_eq_left hc_lt, dite_eq_left hc_lt]
      let mkR2 : (Fin cfg.m → ℤ) → IdealRes cfg.m := fun wOld =>
        ⟨fun j => (dem.w j + wOld j) / 2, dem.ar,
         s1.uf3 + s2.uf3 + dem.uf3, s1.uf2 + s2.uf2 + dem.uf2 + 1,
         s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩
      trans (∑' r : IdealRes cfg.m, ∑' wOld : Fin cfg.m → ℤ,
          (if r = mkR2 wOld then G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld else 0) * Ψ r.w)
      · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      rw [tsum_comm]; exact tsum_congr fun wOld => by rw [tsum_eq_single (mkR2 wOld) (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]
  rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hfold ar)]
  have hdem : ∀ (S2 : FullSkel cfg), G.fullSkelValid S2 → (∑' ar2, fullArenaPMF S2 ar2 * contS2 ar2) ≤ B := fun S2 hS2 => by
    suffices h : (∑' ar2, fullArenaPMF S2 ar2 * contS2 ar2) ≤
        B + (0 : ℝ≥0∞) * (3 * G.hiBadUnit 4 + 2 * ENNReal.ofReal (G.K 3 * G.babaiTail 3) + G.hiBadRem S2.hi 4) by
      simpa only [zero_mul, add_zero] using h
    have hcont : (∑' ar2, fullArenaPMF S2 ar2 * contS2 ar2) =
        ∑' ar2, fullArenaPMF S2 ar2 * ∑' dem, G.idealSample 3 ar2 dem * ((0 : ℝ≥0∞) * (dem.badStore : ℝ≥0∞) + (0 : ℝ≥0∞) * (dem.uf3 : ℝ≥0∞) + contDem dem.w dem.ar) := by
      simp only [zero_mul, zero_add]; rfl
    rw [hcont]
    refine G.idealSample3_full_eval_uf 0 0 S2 hS2 contDem B ?_
    intro S2' hS2' hqs2' _ S_hi' _ p_d hp_d
    dsimp only; simp only [zero_mul]
    let p_s3 : Fin (2 ^ (cfg.desc 3).a) → PMF (Fin cfg.m → ℤ) := fun c3 =>
      match S2'.qs3 c3 with | p :: _ => p | [] => G.idealCosetPMF 3 (by decide) (by omega) c3
    have hps3 : ∀ c3, G.IsGoodCosetDist 3 (by decide) (by omega) c3 (G.K 3) (p_s3 c3) := fun c3 => by
      dsimp only [p_s3]; cases hq : S2'.qs3 c3 with
      | nil => exact G.idealCosetPMF_isGood (by decide) (by omega) c3 G.K3_ge1
      | cons p rest => exact (hS2'.2.1 c3).2 p (by rw [hq]; exact List.mem_cons_self)
    let p_s2 : Fin (2 ^ (cfg.desc 2).a) → PMF (Fin cfg.m → ℤ) := fun c2 =>
      match S2.qs2 c2 with | p :: _ => p | [] => G.idealCosetPMF 2 (by decide) (by omega) c2
    have hps2 : ∀ c2, G.IsGoodCosetDist 2 (by decide) (by omega) c2 G.K2_fc (p_s2 c2) := fun c2 => by
      dsimp only [p_s2]; cases hq : S2.qs2 c2 with
      | nil => exact G.idealCosetPMF_isGood (by decide) (by omega) c2 G.K2fc_ge1
      | cons p rest => exact (hS2.2.2.1 c2).2 p (by rw [hq]; exact List.mem_cons_self)
    let p_Z : PMF (Fin cfg.m → ℤ) := p_d.bind fun w =>
      let c3 := towerCoset cfg 3 w
      if hc : c3 < 2 ^ (cfg.desc 3).a then (p_s3 ⟨c3, hc⟩).map fun wOld j => (w j + wOld j) / 2 else PMF.pure 0
    let p_W : PMF (Fin cfg.m → ℤ) := p_Z.bind fun z =>
      let c2 := towerCoset cfg 2 z
      if hc : c2 < 2 ^ (cfg.desc 2).a then (p_s2 ⟨c2, hc⟩).map fun zOld j => (z j + zOld j) / 2 else PMF.pure 0
    obtain ⟨hpZ_good, _, hpZ_pt⟩ := G.fifo3_uncond_bounds hp_d p_s3 hps3
    obtain ⟨hpW_supp, hpW_ab⟩ := G.fifo2_uncond_bounds hpZ_good hpZ_pt p_s2 hps2
    have hpop2 : ∀ (S_any : FullSkel cfg), S_any.qs2 = S2.qs2 → ∀ z,
        (∑' ar', fullArenaPMF S_any ar' * contDem z ar') =
        ∑' wOld, (p_s2 ⟨towerCoset cfg 2 z, towerCoset_lt G.hValid (by decide) (by omega) z⟩) wOld *
          Ψ (fun j => (z j + wOld j) / 2) := fun S_any hq2 z => by
      set c2 : Fin (2 ^ (cfg.desc 2).a) := ⟨towerCoset cfg 2 z, towerCoset_lt G.hValid (by decide) (by omega) z⟩
      have hps_eq : (match S_any.qs2 c2 with | p :: _ => p | [] => G.idealCosetPMF 2 (by decide) (by omega) c2) = p_s2 c2 := by
        dsimp only [p_s2]; rw [hq2]
      have hp := G.pop2_eval S_any c2 (fun wOld _ => Ψ (fun j => (z j + wOld j) / 2))
      dsimp only at hp
      have hp' : (∑' ar', fullArenaPMF S_any ar' * match ar'.fifo 2 c2.val with
          | wOld :: _ => Ψ (fun j => (z j + wOld j) / 2)
          | [] => ∑' wOld, p_s2 c2 wOld * Ψ (fun j => (z j + wOld j) / 2)) =
          ∑' wOld, p_s2 c2 wOld * ∑' ar', fullArenaPMF ⟨S_any.hi, S_any.qs3, Function.update S_any.qs2 c2 (S_any.qs2 c2).tail, S_any.os1⟩ ar' * Ψ (fun j => (z j + wOld j) / 2) := by
        rw [← hps_eq]; exact hp
      rw [← hps_eq] at hp'
      have har1 : ∀ wOld : Fin cfg.m → ℤ, (∑' ar', fullArenaPMF ⟨S_any.hi, S_any.qs3, Function.update S_any.qs2 c2 (S_any.qs2 c2).tail, S_any.os1⟩ ar' * Ψ (fun j => (z j + wOld j) / 2)) = Ψ (fun j => (z j + wOld j) / 2) := fun wOld => by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [tsum_congr fun wOld => congrArg (_ * ·) (har1 wOld), hps_eq] at hp'
      refine (tsum_congr fun ar' => ?_).trans hp'
      dsimp only [contDem]; rw [dite_eq_left c2.isLt]
      cases hq : ar'.fifo 2 c2.val with
      | cons wOld rest => rfl
      | nil =>
        by_cases har' : fullArenaPMF S_any ar' = 0
        · simp only [har', zero_mul]
        · have hlen := (fullArenaPMF_low_props S_any ar' har').2.1 c2
          rw [hq, List.length_nil] at hlen
          have hqn : S_any.qs2 c2 = [] := List.eq_nil_of_length_eq_zero hlen.symm
          rw [hqn] at hps_eq; rw [← hps_eq]
    have hrew1 : (∑ c3 : Fin (2 ^ (cfg.desc 3).a), ENNReal.ofReal (∑' w, if towerCoset cfg 3 w = c3.val then pmfR p_d w else 0) *
          (let Zp := ∑' w, if towerCoset cfg 3 w = c3.val then pmfR p_d w else 0
           let pc := if h : 0 < Zp then condCosetPMF cfg 3 c3.val p_d h else G.idealCosetPMF 3 (by decide) (by omega) c3
           let S_pop : FullSkel cfg := ⟨S_hi', Function.update S2'.qs3 c3 (S2'.qs3 c3).tail, S2'.qs2, S2'.os1⟩
           ∑' z, combPMF pc (p_s3 c3) z * ∑' ar', fullArenaPMF S_pop ar' * contDem z ar')) =
        ∑' z, p_Z z * ∑' wOld, (p_s2 ⟨towerCoset cfg 2 z, towerCoset_lt G.hValid (by decide) (by omega) z⟩) wOld *
          Ψ (fun j => (z j + wOld j) / 2) := by
      have hterm : ∀ c3 : Fin (2 ^ (cfg.desc 3).a),
          ENNReal.ofReal (∑' w, if towerCoset cfg 3 w = c3.val then pmfR p_d w else 0) *
            (let Zp := ∑' w, if towerCoset cfg 3 w = c3.val then pmfR p_d w else 0
             let pc := if h : 0 < Zp then condCosetPMF cfg 3 c3.val p_d h else G.idealCosetPMF 3 (by decide) (by omega) c3
             let S_pop : FullSkel cfg := ⟨S_hi', Function.update S2'.qs3 c3 (S2'.qs3 c3).tail, S2'.qs2, S2'.os1⟩
             ∑' z, combPMF pc (p_s3 c3) z * ∑' ar', fullArenaPMF S_pop ar' * contDem z ar') =
          ∑' w, (if towerCoset cfg 3 w = c3.val then p_d w else 0) *
            ∑' z, ((p_s3 c3).map fun wOld j => (w j + wOld j) / 2) z *
              ∑' wOld, (p_s2 ⟨towerCoset cfg 2 z, towerCoset_lt G.hValid (by decide) (by omega) z⟩) wOld *
                Ψ (fun j => (z j + wOld j) / 2) := fun c3 => by
        obtain ⟨hZp_pos, _⟩ := G.condCoset_isGood (by decide) (by omega) hp_d c3
        dsimp only; rw [dite_eq_left hZp_pos]
        rw [tsum_congr fun z => congrArg (_ * ·) (hpop2 ⟨S_hi', Function.update S2'.qs3 c3 (S2'.qs3 c3).tail, S2'.qs2, S2'.os1⟩ hqs2' z)]
        rw [tsum_condCoset_eq cfg 3 c3.val p_d hZp_pos]
        refine congrArg (ENNReal.ofReal _ * ·) ?_; unfold combPMF
        trans (∑' z : Fin cfg.m → ℤ, ∑' w : Fin cfg.m → ℤ, condCosetPMF cfg 3 c3.val p_d hZp_pos w *
            (((p_s3 c3).map fun wOld j => (w j + wOld j) / 2) z *
              ∑' wOld, (p_s2 ⟨towerCoset cfg 2 z, towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z⟩) wOld *
                Ψ (fun j => (z j + wOld j) / 2)))
        · exact tsum_congr fun z => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun w => mul_assoc _ _ _
        rw [tsum_comm]; exact tsum_congr fun w => ENNReal.tsum_mul_left
      rw [Finset.sum_congr rfl fun c3 _ => hterm c3, ← ennreal_tsum_sum]
      let gZ : (Fin cfg.m → ℤ) → ℝ≥0∞ := fun z =>
        ∑' wOld, (p_s2 ⟨towerCoset cfg 2 z, towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z⟩) wOld *
          Ψ (fun j => (z j + wOld j) / 2)
      change (∑' w, ∑ c3 : Fin (2 ^ (cfg.desc 3).a), (if towerCoset cfg 3 w = c3.val then p_d w else 0) *
          ∑' z, ((p_s3 c3).map fun wOld j => (w j + wOld j) / 2) z * gZ z) = ∑' z, p_Z z * gZ z
      trans (∑' w, p_d w * ∑' z, (if hc : towerCoset cfg 3 w < 2 ^ (cfg.desc 3).a then
          (p_s3 ⟨towerCoset cfg 3 w, hc⟩).map fun wOld j => (w j + wOld j) / 2 else PMF.pure 0) z * gZ z)
      · refine tsum_congr fun w => ?_
        have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 3) (by omega) w
        rw [Finset.sum_eq_single ⟨towerCoset cfg 3 w, hc_lt⟩
          (fun c3 _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm)), zero_mul])
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, dite_eq_left hc_lt]
      · symm
        trans (∑' z, ∑' w, p_d w * ((if hc : towerCoset cfg 3 w < 2 ^ (cfg.desc 3).a then
            (p_s3 ⟨towerCoset cfg 3 w, hc⟩).map fun wOld j => (w j + wOld j) / 2 else PMF.pure 0) z * gZ z))
        · exact tsum_congr fun z => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun w => mul_assoc _ _ _
        rw [tsum_comm]; exact tsum_congr fun w => ENNReal.tsum_mul_left
    have hrew2 : (∑' z, p_Z z * ∑' wOld, (p_s2 ⟨towerCoset cfg 2 z, towerCoset_lt G.hValid (by decide) (by omega) z⟩) wOld *
          Ψ (fun j => (z j + wOld j) / 2)) = ∑' w, p_W w * Ψ w := by
      symm; classical
      trans (∑' w, ∑' z, p_Z z * ((if hc : towerCoset cfg 2 z < 2 ^ (cfg.desc 2).a then
          (p_s2 ⟨towerCoset cfg 2 z, hc⟩).map fun zOld j => (z j + zOld j) / 2 else PMF.pure 0) w * Ψ w))
      · exact tsum_congr fun w => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun z => mul_assoc _ _ _
      rw [tsum_comm]; refine tsum_congr fun z => ?_
      rw [ENNReal.tsum_mul_left]; refine congrArg (p_Z z * ·) ?_
      have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z
      rw [dite_eq_left hc_lt]
      trans (∑' w, ∑' wOld, (if w = fun j => (z j + wOld j) / 2 then p_s2 ⟨towerCoset cfg 2 z, hc_lt⟩ wOld else 0) * Ψ w)
      · exact tsum_congr fun w => by
          rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          exact tsum_congr fun _ => by convert rfl
      rw [tsum_comm]; exact tsum_congr fun wOld => by rw [tsum_eq_single _ (fun w hw => by rw [ite_eq_right hw, zero_mul]), ite_eq_left rfl]
    simp only [ite_self, zero_add]
    dsimp only [p_s3] at hrew1
    calc _ = ∑' z, p_Z z * ∑' wOld, (p_s2 ⟨towerCoset cfg 2 z, towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z⟩) wOld * Ψ (fun j => (z j + wOld j) / 2) := by
          refine (Finset.sum_congr rfl fun c3 _ => ?_).trans hrew1
          refine congrArg (_ * ·) (tsum_congr fun z => congrArg (· * _) (congrArg (· z) (congrArg (fun p => combPMF p _) ?_)))
          split_ifs <;> rfl
      _ = ∑' w, p_W w * Ψ w := hrew2
      _ ≤ B + 0 := (hB p_W hpW_supp hpW_ab).trans (le_add_right le_rfl)
  have h1 : ∀ S1 : FullSkel cfg, G.fullSkelValid S1 → (∑' ar1, fullArenaPMF S1 ar1 * contS1 ar1) ≤ B := fun S1 hS1 =>
    G.idealSupply2_eval_cont S1 hS1 contS2 (fun _ => B) B (fun S' hS' => hdem S' hS') (fun p_Z _ _ _ => by
      rw [← Finset.sum_mul, sum_coset_pmfR_eq_one G.hValid (by decide) (by omega) p_Z, one_mul])
  exact G.idealSupply2_eval_cont S hS contS1 (fun _ => B) B (fun S' hS' => h1 S' hS') (fun p_Z _ _ _ => by
    rw [← Finset.sum_mul, sum_coset_pmfR_eq_one G.hValid (by decide) (by omega) p_Z, one_mul])

end GoodTowerData
end Submission.Tower
