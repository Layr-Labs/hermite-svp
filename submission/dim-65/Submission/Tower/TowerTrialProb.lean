import Submission.Tower.TowerTrialBadStore

/-!
# End-to-End 1-FIFO Single-Trial Tower Probability Bound (`TowerTrialProb`)

Proves:
1. `idealTowerRun_miss_le` (`≤ ENNReal.ofReal G.lvl1MissBound`) using the tight 1-FIFO
   2-parameter linear supermartingale with `pNone c := K 2 * qc c` and `b_t' := max 1 (b_t / K 2)`.
2. `towerRunModel_good_trial_miss_le` (master single-trial bound for `FullProgramProb`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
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
-- Section 1: Level-1 Miss Bound (`idealTowerRun_miss_le`)
-- =====================================================================

private theorem idealSample2_os1_fold
    (Φ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞) (ar : TowerArenaState cfg.m) :
    let contDem : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun z ar =>
      let c := towerCoset cfg 2 z
      if hc : c < 2 ^ (cfg.desc 2).a then
        match ar.fifo 2 c with
        | wOld :: rest => Φ (fun j => (z j + wOld j) / 2) (ar.setFifo 2 c rest)
        | [] => ∑' (wOld : Fin cfg.m → ℤ), G.idealCosetPMF 2 (by decide) (by have := G.hValid.hLf4; omega) ⟨c, hc⟩ wOld * Φ (fun j => (z j + wOld j) / 2) ar
      else Φ 0 ar
    let contS2 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar2 => ∑' dem, G.idealSample 3 ar2 dem * contDem dem.w dem.ar
    let contS1 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar1 => ∑' s2, G.idealSupplyOne 2 ar1 s2 * contS2 s2.ar
    (∑' r, G.idealSample 2 ar r * Φ r.w r.ar) = ∑' s1, G.idealSupplyOne 2 ar s1 * contS1 s1.ar := by
  have hLf4 := G.hValid.hLf4
  intro contDem contS2 contS1
  rw [G.idealSample2_bind_eq ar]; classical
  trans (∑' r : IdealRes cfg.m, ∑' s1 : IdealRes cfg.m, G.idealSupplyOne 2 ar s1 * (((G.idealSupplyOne 2 s1.ar).bind fun s2 => (G.idealSample 3 s2.ar).bind (G.dem2PMF s1 s2)) r * Φ r.w r.ar))
  · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s1 => mul_assoc _ _ _
  rw [tsum_comm]; refine tsum_congr fun s1 => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 2 ar s1 * ·) ?_
  trans (∑' r : IdealRes cfg.m, ∑' s2 : IdealRes cfg.m, G.idealSupplyOne 2 s1.ar s2 * (((G.idealSample 3 s2.ar).bind (G.dem2PMF s1 s2)) r * Φ r.w r.ar))
  · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s2 => mul_assoc _ _ _
  rw [tsum_comm]; refine tsum_congr fun s2 => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 2 s1.ar s2 * ·) ?_
  trans (∑' r : IdealRes cfg.m, ∑' dem : IdealRes cfg.m, G.idealSample 3 s2.ar dem * (G.dem2PMF s1 s2 dem r * Φ r.w r.ar))
  · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun dem => mul_assoc _ _ _
  rw [tsum_comm]; refine tsum_congr fun dem => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSample 3 s2.ar dem * ·) ?_
  have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) dem.w
  dsimp only [dem2PMF, contDem]
  cases hq : dem.ar.fifo 2 (towerCoset cfg 2 dem.w) with
  | cons _ _ =>
    rw [dite_eq_left hc_lt, tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul, dite_eq_left hc_lt]
  | nil =>
    rw [dite_eq_left hc_lt, dite_eq_left hc_lt]
    trans (∑' r : IdealRes cfg.m, ∑' wOld : Fin cfg.m → ℤ, (if r = (⟨fun j => (dem.w j + wOld j) / 2, dem.ar, s1.uf2 + s2.uf2 + dem.uf2 + 1, s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩ : IdealRes cfg.m) then G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld else 0) * Φ r.w r.ar)
    · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]; exact tsum_congr fun wOld => by rw [tsum_eq_single _ (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]

private theorem idealSample2_os1_dem (S : FullSkel cfg)
    (Φ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞)
    (Ψ : (Fin cfg.m → ℤ) → ℝ≥0∞) (B : ℝ≥0∞)
    (hΦ : ∀ (S_p : FullSkel cfg), G.fullSkelValid S_p → S_p.os1 = S.os1 →
      ∀ w, cfg.lvlMem 2 w → (∑' ar', fullArenaPMF S_p ar' * Φ w ar') ≤ Ψ w)
    (hB : ∀ (p_W : PMF (Fin cfg.m → ℤ)),
      (∀ w, p_W w ≠ 0 → cfg.lvlMem 2 w) →
      (∃ a_t b_t : ℝ, 0 < a_t ∧ a_t ≤ 1 ∧ 1 ≤ b_t ∧ 1 / G.alpha ≤ a_t ∧ b_t ≤ G.K_span * a_t ∧
        ∀ w : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w},
          a_t * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1) ≤ pmfR p_W w.val ∧
          pmfR p_W w.val ≤ b_t * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1)) →
      (∑' w, p_W w * Ψ w) ≤ B)
    (S2 : FullSkel cfg) (hS2 : G.fullSkelValid S2) (hos12 : S2.os1 = S.os1) :
    let contDem : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun z ar =>
      let c := towerCoset cfg 2 z
      if hc : c < 2 ^ (cfg.desc 2).a then
        match ar.fifo 2 c with
        | wOld :: rest => Φ (fun j => (z j + wOld j) / 2) (ar.setFifo 2 c rest)
        | [] => ∑' (wOld : Fin cfg.m → ℤ), G.idealCosetPMF 2 (by decide) (by have := G.hValid.hLf4; omega) ⟨c, hc⟩ wOld * Φ (fun j => (z j + wOld j) / 2) ar
      else Φ 0 ar
    (∑' ar2, fullArenaPMF S2 ar2 * ∑' dem, G.idealSample 3 ar2 dem * contDem dem.w dem.ar) ≤ B := by
  have hLf4 := G.hValid.hLf4
  intro contDem
  have h0 := G.idealSample3_full_eval 0 S2 hS2 contDem B ?_
  · simpa only [zero_mul, zero_add, add_zero] using h0
  intro S_hi' hS_hi' p_Z hpZ; simp only [zero_mul, add_zero]
  let S2' : FullSkel cfg := ⟨S_hi', S2.qs2, S2.os1⟩
  have hS2' : G.fullSkelValid S2' := ⟨hS_hi', hS2.2.1, hS2.2.2⟩
  let p_s2 : Fin (2 ^ (cfg.desc 2).a) → PMF (Fin cfg.m → ℤ) := fun c2 =>
    match S2'.qs2 c2 with | p :: _ => p | [] => G.idealCosetPMF 2 (by decide) (by omega) c2
  have hps2 : ∀ c2, G.IsGoodCosetDist 2 (by decide) (by omega) c2 (G.K 2) (p_s2 c2) := fun c2 => by
    dsimp only [p_s2]; cases hq : S2'.qs2 c2 with
    | nil => exact G.idealCosetPMF_isGood (by decide) (by omega) c2 G.K2_ge1
    | cons p rest => exact (hS2'.2.1 c2).2 p (by rw [hq]; exact List.mem_cons_self)
  let p_W : PMF (Fin cfg.m → ℤ) := p_Z.bind fun z =>
    let c2 := towerCoset cfg 2 z
    if hc : c2 < 2 ^ (cfg.desc 2).a then (p_s2 ⟨c2, hc⟩).map fun zOld j => (z j + zOld j) / 2 else PMF.pure 0
  obtain ⟨hpW_supp, _, hpW_ab⟩ := G.fifo2_uncond_bounds hpZ p_s2 hps2
  have hle : (∑' z, p_Z z * ∑' ar', fullArenaPMF S2' ar' * contDem z ar') ≤
      ∑' z, p_Z z * ∑' wOld, p_s2 ⟨towerCoset cfg 2 z, towerCoset_lt G.hValid (by decide) (by omega) z⟩ wOld * Ψ (fun j => (z j + wOld j) / 2) := by
    refine tsum_le_tsum fun z => ?_
    by_cases hcz : p_Z z = 0; · simp only [hcz, zero_mul, le_refl]
    have hzm : cfg.lvlMem 3 z := hpZ.1 z hcz
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    let c2 : Fin (2 ^ (cfg.desc 2).a) := ⟨towerCoset cfg 2 z, towerCoset_lt G.hValid (by decide) (by omega) z⟩
    let S_pop2 : FullSkel cfg := ⟨S2'.hi, Function.update S2'.qs2 c2 (S2'.qs2 c2).tail, S2'.os1⟩
    have hSp2_v := G.pop2_valid S2' hS2' S2'.hi hS2'.1 c2
    have hpop := G.pop2_eval_eq S2' c2 (fun wOld ar' => Φ (fun j => (z j + wOld j) / 2) ar')
    dsimp only at hpop
    have hrew_z : (∑' ar', fullArenaPMF S2' ar' * contDem z ar') =
        ∑' ar', fullArenaPMF S2' ar' * (match ar'.fifo 2 c2.val with
          | wOld :: rest => Φ (fun j => (z j + wOld j) / 2) (ar'.setFifo 2 c2.val rest)
          | [] => ∑' wOld, G.idealCosetPMF 2 (by decide) (by omega) c2 wOld * Φ (fun j => (z j + wOld j) / 2) ar') :=
      tsum_congr fun ar' => by dsimp only [contDem]; rw [dite_eq_left c2.isLt]
    refine (le_of_eq hrew_z).trans ((le_of_eq hpop).trans (tsum_le_tsum fun wOld => ?_))
    by_cases ho : p_s2 c2 wOld = 0
    · dsimp only [p_s2] at ho ⊢
      cases hq : S2'.qs2 c2 with
      | nil => simp only [hq] at ho ⊢; rw [ho, zero_mul, zero_mul]
      | cons p tail => simp only [hq] at ho ⊢; rw [ho, zero_mul, zero_mul]
    · have hom := (hps2 c2).1 wOld ho
      exact mul_le_mul_of_nonneg_left (hΦ S_pop2 hSp2_v hos12 _ (G.comb_lvlMem (by decide : 1 ≤ 2) (by omega) c2 hzm hom.1 rfl hom.2)) zero_le
  exact hle.trans ((le_of_eq (G.recomb_c2 p_Z p_s2 Ψ)).trans (hB p_W hpW_supp hpW_ab))

/-- `idealSample 2` evaluation when the continuation is bounded by a function of `w` for any valid `S_p` preserving `S.os1`. -/
private theorem idealSample2_os1_eval (S : FullSkel cfg) (hS : G.fullSkelValid S)
    (Φ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞)
    (Ψ : (Fin cfg.m → ℤ) → ℝ≥0∞) (B : ℝ≥0∞)
    (hΦ : ∀ (S_p : FullSkel cfg), G.fullSkelValid S_p → S_p.os1 = S.os1 →
      ∀ w, cfg.lvlMem 2 w → (∑' ar', fullArenaPMF S_p ar' * Φ w ar') ≤ Ψ w)
    (hB : ∀ (p_W : PMF (Fin cfg.m → ℤ)),
      (∀ w, p_W w ≠ 0 → cfg.lvlMem 2 w) →
      (∃ a_t b_t : ℝ, 0 < a_t ∧ a_t ≤ 1 ∧ 1 ≤ b_t ∧ 1 / G.alpha ≤ a_t ∧ b_t ≤ G.K_span * a_t ∧
        ∀ w : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w},
          a_t * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1) ≤ pmfR p_W w.val ∧
          pmfR p_W w.val ≤ b_t * (gaussianRho (G.s 1) (G.emb w.val) / G.Z 1)) →
      (∑' w, p_W w * Ψ w) ≤ B) :
    (∑' ar, fullArenaPMF S ar * ∑' r, G.idealSample 2 ar r * Φ r.w r.ar) ≤ B := by
  let contDem : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun z ar =>
    let c := towerCoset cfg 2 z
    if hc : c < 2 ^ (cfg.desc 2).a then
      match ar.fifo 2 c with
      | wOld :: rest => Φ (fun j => (z j + wOld j) / 2) (ar.setFifo 2 c rest)
      | [] => ∑' (wOld : Fin cfg.m → ℤ), G.idealCosetPMF 2 (by decide) (by have := G.hValid.hLf4; omega) ⟨c, hc⟩ wOld * Φ (fun j => (z j + wOld j) / 2) ar
    else Φ 0 ar
  let contS2 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar2 => ∑' dem, G.idealSample 3 ar2 dem * contDem dem.w dem.ar
  let contS1 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar1 => ∑' s2, G.idealSupplyOne 2 ar1 s2 * contS2 s2.ar
  rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (G.idealSample2_os1_fold Φ ar)]
  exact G.idealSupply2_eval_os1 S hS contS1 B fun S1 hS1 hos11 =>
    G.idealSupply2_eval_os1 S1 hS1 contS2 B fun S2 hS2 hos12 =>
      G.idealSample2_os1_dem S Φ Ψ B hΦ hB S2 hS2 (hos12.trans hos11)

private theorem fullSkel_setOneSlot1_valid_eq (S_p : FullSkel cfg) (hSp : G.fullSkelValid S_p)
    (c : Fin (2 ^ (cfg.desc 1).a)) (v : Option (Fin cfg.m → ℤ))
    (hv : ∀ u, v = some u → cfg.lvlMem 2 u ∧ towerCoset cfg 1 u = c.val) :
    G.fullSkelValid ⟨S_p.hi, S_p.qs2, fun c' => if c' = c.val then v else S_p.os1 c'⟩ :=
  ⟨hSp.1, hSp.2.1, fun c' u hu => by
    dsimp only at hu
    by_cases hc : c' = c.val
    · rw [ite_eq_left hc] at hu; subst hc; exact ⟨c.isLt, (hv u hu).1, (hv u hu).2⟩
    · rw [ite_eq_right hc] at hu; exact hSp.2.2 c' u hu⟩

private noncomputable def qc1 (c : Fin (2 ^ (cfg.desc 1).a)) : ℝ :=
  (∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 1 w},
    gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by have := G.hValid.hLf4; omega) c j + 2 * u.val j))) / G.Z 1

private noncomputable def qHit1 (c : Fin (2 ^ (cfg.desc 1).a)) (wOld : Fin cfg.m → ℤ) : ℝ :=
  ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 1 w},
    if isShort (fun j => ((G.rep 1 (by decide) (by have := G.hValid.hLf4; omega) c j + 2 * u.val j) + wOld j) / 2)
    then gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by have := G.hValid.hLf4; omega) c j + 2 * u.val j)) / (G.Z 1 * G.qc1 c)
    else 0

private noncomputable def qIdeal1 (c : Fin (2 ^ (cfg.desc 1).a)) : ℝ :=
  ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 1 w},
    (gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by have := G.hValid.hLf4; omega) c j + 2 * u.val j)) / (G.Z 1 * G.qc1 c)) *
    G.qHit1 c (fun j => G.rep 1 (by decide) (by have := G.hValid.hLf4; omega) c j + 2 * u.val j)

private noncomputable def pMin1 (c : Fin (2 ^ (cfg.desc 1).a)) : ℝ := G.qc1 c / G.alpha
private noncomputable def pNone1 (c : Fin (2 ^ (cfg.desc 1).a)) : ℝ := G.K 2 * G.qc1 c
private noncomputable def qbar1 (c : Fin (2 ^ (cfg.desc 1).a)) : ℝ := G.qIdeal1 c / G.K_span ^ 2
private noncomputable def stOf1 (os1 : ℕ → Option (Fin cfg.m → ℤ)) (c : Fin (2 ^ (cfg.desc 1).a)) : Option ℝ :=
  (os1 c.val).map (fun wOld => G.qHit1 c wOld / G.K_span)

/-- Master 1-FIFO Level-1 miss bound: `Pr[r.hit = false] ≤ ENNReal.ofReal G.lvl1MissBound`. -/
theorem idealTowerRun_miss_le :
    (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * (if r.hit = false then (1 : ℝ≥0∞) else 0)) ≤
      ENNReal.ofReal G.lvl1MissBound := by
  have hLf4 := G.hValid.hLf4
  have hK2_ge1 : 1 ≤ G.K 2 := G.K2_ge1
  have hK2_pos : 0 < G.K 2 := G.K2_pos
  have halpha_ge1 : 1 ≤ G.alpha := G.alpha_ge1
  have hKspan_ge1 : 1 ≤ G.K_span := G.Kspan_ge1
  have halpha_pos : 0 < G.alpha := lt_of_lt_of_le zero_lt_one halpha_ge1
  have hKspan_pos : 0 < G.K_span := lt_of_lt_of_le zero_lt_one hKspan_ge1
  have hKspan_eq : G.K_span = G.K 2 * G.alpha := by rw [G.hKspan_def, G.halpha_def]; ring
  let qc := G.qc1
  let qHit := G.qHit1
  let qIdeal := G.qIdeal1
  let pMin := G.pMin1
  let pNone := G.pNone1
  let qbar := G.qbar1
  let stOf := G.stOf1
  have hqc_bds : ∀ c, 1 / G.A0 ≤ qc c ∧ G.K 2 * qc c ≤ 1 / 2 := G.hq1_cos_bds
  have hqc_pos : ∀ c, 0 < qc c := fun c => lt_of_lt_of_le (div_pos one_pos G.hA0_pos) (hqc_bds c).1
  have hqHit_summ : ∀ (c : Fin (2 ^ (cfg.desc 1).a)) (wOld : Fin cfg.m → ℤ),
      Summable (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem 1 w} =>
        if isShort (fun j => ((G.rep 1 (by decide) (by omega) c j + 2 * u.val j) + wOld j) / 2)
        then gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / (G.Z 1 * qc c)
        else 0) := fun c wOld =>
    ((G.idealCoset1_summable c).div_const (G.Z 1 * qc c)).of_nonneg_of_le
      (fun u => by split_ifs; exact div_nonneg (gaussianRho_pos _ _).le (mul_pos (G.hZ_pos 1 (by omega)) (hqc_pos c)).le; exact le_rfl)
      (fun u => by split_ifs; exact le_rfl; exact div_nonneg (gaussianRho_pos _ _).le (mul_pos (G.hZ_pos 1 (by omega)) (hqc_pos c)).le)
  have hqHit_bds : ∀ c wOld, 0 ≤ qHit c wOld ∧ qHit c wOld ≤ 1 := fun c wOld => by
    refine ⟨tsum_nonneg fun u => by split_ifs; exact div_nonneg (gaussianRho_pos _ _).le (mul_pos (G.hZ_pos 1 (by omega)) (hqc_pos c)).le; exact le_rfl, ?_⟩
    calc qHit c wOld ≤ ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 1 w}, gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / (G.Z 1 * qc c) :=
          (hqHit_summ c wOld).tsum_le_tsum (fun u => by split_ifs; exact le_rfl; exact div_nonneg (gaussianRho_pos _ _).le (mul_pos (G.hZ_pos 1 (by omega)) (hqc_pos c)).le)
            ((G.idealCoset1_summable c).div_const _)
      _ = 1 := by rw [tsum_div_const]; dsimp only [qc, qc1]; field_simp [(G.hZ_pos 1 (by omega)).ne', (G.idealCoset1_tsum_pos c).ne']
  have hqIdeal_summ : ∀ c, Summable (fun u : {w : Fin cfg.m → ℤ // cfg.lvlMem 1 w} =>
      (gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / (G.Z 1 * qc c)) *
      qHit c (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) := fun c =>
    ((G.idealCoset1_summable c).div_const (G.Z 1 * qc c)).of_nonneg_of_le
      (fun u => mul_nonneg (div_nonneg (gaussianRho_pos _ _).le (mul_pos (G.hZ_pos 1 (by omega)) (hqc_pos c)).le) (hqHit_bds c _).1)
      (fun u => mul_le_of_le_one_right (div_nonneg (gaussianRho_pos _ _).le (mul_pos (G.hZ_pos 1 (by omega)) (hqc_pos c)).le) (hqHit_bds c _).2)
  have hqIdeal_bds : ∀ c, 0 ≤ qIdeal c ∧ qIdeal c ≤ 1 := fun c => by
    refine ⟨tsum_nonneg fun u => mul_nonneg (div_nonneg (gaussianRho_pos _ _).le (mul_pos (G.hZ_pos 1 (by omega)) (hqc_pos c)).le) (hqHit_bds c _).1, ?_⟩
    calc qIdeal c ≤ ∑' u : {w : Fin cfg.m → ℤ // cfg.lvlMem 1 w}, gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / (G.Z 1 * qc c) :=
          (hqIdeal_summ c).tsum_le_tsum (fun u => mul_le_of_le_one_right (div_nonneg (gaussianRho_pos _ _).le (mul_pos (G.hZ_pos 1 (by omega)) (hqc_pos c)).le) (hqHit_bds c _).2)
            ((G.idealCoset1_summable c).div_const _)
      _ = 1 := by rw [tsum_div_const]; dsimp only [qc, qc1]; field_simp [(G.hZ_pos 1 (by omega)).ne', (G.idealCoset1_tsum_pos c).ne']
  have hpMin_pos : ∀ c, 0 < pMin c := fun c => div_pos (hqc_pos c) halpha_pos
  have hpMin_le : ∀ c, pMin c ≤ pNone c := fun c => by
    dsimp only [pMin, pMin1, pNone, pNone1]
    exact (div_le_self (hqc_pos c).le halpha_ge1).trans (le_mul_of_one_le_left (hqc_pos c).le hK2_ge1)
  have hpNone_half : ∀ c, pNone c ≤ 1 / 2 := fun c => (hqc_bds c).2
  have hqbar_bds : ∀ c, 0 ≤ qbar c ∧ qbar c ≤ 1 := fun c =>
    ⟨div_nonneg (hqIdeal_bds c).1 (sq_nonneg _), (div_le_one (sq_pos_of_pos hKspan_pos)).mpr ((hqIdeal_bds c).2.trans (one_le_pow₀ hKspan_ge1))⟩
  -- Main backward induction on `n` over concrete `S.os1`
  have hl1 : ∀ n (S : FullSkel cfg), G.fullSkelValid S →
      (∑' ar, fullArenaPMF S ar * ∑' r, G.idealLvl1Loop n ar r * (if r.hit = false then (1 : ℝ≥0∞) else 0)) ≤
        ENNReal.ofReal (∏ c : Fin (2 ^ (cfg.desc 1).a), linVal (pMin c) (pNone c) (qbar c) n (stOf S.os1 c)) := by
    intro n; induction n with
    | zero =>
      intro S _
      have hrew : ∀ ar, (∑' r, G.idealLvl1Loop 0 ar r * (if r.hit = false then (1 : ℝ≥0∞) else 0)) = 1 := fun ar => by
        unfold idealLvl1Loop; rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul]; simp only [↓reduceIte]
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hrew ar), ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      have hprod1 : (∏ c : Fin (2 ^ (cfg.desc 1).a), linVal (pMin c) (pNone c) (qbar c) 0 (stOf S.os1 c)) = 1 :=
        Finset.prod_eq_one fun c _ => by dsimp only [stOf, stOf1]; cases S.os1 c.val <;> simp only [Option.map_none, Option.map_some, linVal, linF0, linA, linB, linTriple, zero_mul, sub_zero]
      rw [hprod1, ENNReal.ofReal_one]
    | succ n ih =>
      intro S hS
      let Φ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun w ar1 =>
        let c := towerCoset cfg 1 w
        match ar1.oneSlot 1 c with
        | none => ∑' r2, G.idealLvl1Loop n (ar1.setOneSlot 1 c (some w)) r2 * (if r2.hit = false then (1 : ℝ≥0∞) else 0)
        | some wOld =>
          if isShort (fun j => (w j + wOld j) / 2) then 0
          else ∑' r2, G.idealLvl1Loop n (ar1.setOneSlot 1 c none) r2 * (if r2.hit = false then (1 : ℝ≥0∞) else 0)
      have hfold : ∀ ar, (∑' r, G.idealLvl1Loop (n + 1) ar r * (if r.hit = false then (1 : ℝ≥0∞) else 0)) =
          ∑' r1, G.idealSample 2 ar r1 * Φ r1.w r1.ar := fun ar => by
        unfold idealLvl1Loop; classical
        trans (∑' r, ∑' r1, G.idealSample 2 ar r1 * ((match r1.ar.oneSlot 1 (towerCoset cfg 1 r1.w) with
          | none => (G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w))).map fun (r2 : IdealRunRes cfg.m) =>
              (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2,
                r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
          | some wOld => if isShort (fun j => (r1.w j + wOld j) / 2) then
              PMF.pure (⟨true, r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none, r1.uf2, r1.badStore, r1.nCalls⟩ : IdealRunRes cfg.m)
            else (G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none)).map fun (r2 : IdealRunRes cfg.m) =>
              (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)) r * (if r.hit = false then (1 : ℝ≥0∞) else 0)))
        · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun r1 => mul_assoc _ _ _
        rw [tsum_comm]; refine tsum_congr fun r1 => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSample 2 ar r1 * ·) ?_
        dsimp only [Φ]; cases hos : r1.ar.oneSlot 1 (towerCoset cfg 1 r1.w) with
        | none =>
          trans (∑' r, ∑' r2, (if r = (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m) then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 else 0) * (if r.hit = false then (1 : ℝ≥0∞) else 0))
          · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]; exact tsum_congr fun r2 => by rw [tsum_eq_single (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m) (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]
        | some wOld =>
          by_cases hsh : isShort (fun j => (r1.w j + wOld j) / 2) = true
          · simp only [hsh, ↓reduceIte]; rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul]; simp only [Bool.true_eq_false, ↓reduceIte]
          · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
            trans (∑' r, ∑' r2, (if r = (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m) then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 else 0) * (if r.hit = false then (1 : ℝ≥0∞) else 0))
            · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
            rw [tsum_comm]; exact tsum_congr fun r2 => by rw [tsum_eq_single (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m) (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]
      let Ψ : (Fin cfg.m → ℤ) → ℝ≥0∞ := fun w =>
        let c : Fin (2 ^ (cfg.desc 1).a) := ⟨towerCoset cfg 1 w, towerCoset_lt G.hValid (by decide) (by omega) w⟩
        let rest := ∏ c' ∈ Finset.univ.erase c, linVal (pMin c') (pNone c') (qbar c') n (stOf S.os1 c')
        match S.os1 c.val with
        | none => ENNReal.ofReal (linVal (pMin c) (pNone c) (qbar c) n (some (qHit c w / G.K_span)) * rest)
        | some wOld => if isShort (fun j => (w j + wOld j) / 2) then 0 else ENNReal.ofReal (linF0 (pMin c) (pNone c) (qbar c) n * rest)
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hfold ar)]
      refine G.idealSample2_os1_eval S hS Φ Ψ (ENNReal.ofReal (∏ c : Fin (2 ^ (cfg.desc 1).a), linVal (pMin c) (pNone c) (qbar c) (n + 1) (stOf S.os1 c))) ?_ ?_
      · intro S_p hSp hos1p w hwm
        let c : Fin (2 ^ (cfg.desc 1).a) := ⟨towerCoset cfg 1 w, towerCoset_lt G.hValid (by decide) (by omega) w⟩
        have hstep_os1 : ∀ v : Option (Fin cfg.m → ℤ),
            (∀ u, v = some u → cfg.lvlMem 2 u ∧ towerCoset cfg 1 u = c.val) →
            (∑' ar', fullArenaPMF S_p ar' * ∑' r2, G.idealLvl1Loop n (ar'.setOneSlot 1 c.val v) r2 * (if r2.hit = false then (1 : ℝ≥0∞) else 0)) ≤
              ENNReal.ofReal (linVal (pMin c) (pNone c) (qbar c) n (v.map fun wOld => qHit c wOld / G.K_span) *
                ∏ c' ∈ Finset.univ.erase c, linVal (pMin c') (pNone c') (qbar c') n (stOf S.os1 c')) := fun v hv => by
          let Sv : FullSkel cfg := ⟨S_p.hi, S_p.qs2, fun c' => if c' = c.val then v else S_p.os1 c'⟩
          have hSv : G.fullSkelValid Sv := G.fullSkel_setOneSlot1_valid_eq S_p hSp c v hv
          have hmap_ar : (∑' a, fullArenaPMF S_p a * ∑' r2, G.idealLvl1Loop n (a.setOneSlot 1 c.val v) r2 * (if r2.hit = false then (1 : ℝ≥0∞) else 0)) =
              ∑' ar', fullArenaPMF Sv ar' * ∑' r2, G.idealLvl1Loop n ar' r2 * (if r2.hit = false then (1 : ℝ≥0∞) else 0) := by
            dsimp only [Sv]; rw [← fullArenaPMF_setOneSlot1 S_p c.val v]; symm; classical
            let gL := fun ar' => ∑' r2, G.idealLvl1Loop n ar' r2 * (if r2.hit = false then (1 : ℝ≥0∞) else 0)
            trans (∑' ar', ∑' a, fullArenaPMF S_p a * ((if ar' = a.setOneSlot 1 c.val v then (1 : ℝ≥0∞) else 0) * gL ar'))
            · exact tsum_congr fun ar' => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]; refine tsum_congr fun a => by by_cases he : ar' = a.setOneSlot 1 c.val v <;> simp only [he, ↓reduceIte, one_mul, zero_mul, mul_zero, gL]
            rw [tsum_comm]; exact tsum_congr fun a => by rw [tsum_eq_single (a.setOneSlot 1 c.val v) (fun ar' hne => by rw [ite_eq_right hne, zero_mul, mul_zero]), ite_eq_left rfl, one_mul]
          rw [hmap_ar]; refine (ih Sv hSv).trans (le_of_eq (congrArg ENNReal.ofReal ?_))
          rw [← Finset.mul_prod_erase Finset.univ (fun c' => linVal (pMin c') (pNone c') (qbar c') n (stOf Sv.os1 c')) (Finset.mem_univ c)]
          refine congrArg₂ (· * ·) ?_ ?_
          · exact congrArg (linVal (pMin c) (pNone c) (qbar c) n) (by dsimp only [stOf, stOf1, Sv]; rw [ite_eq_left rfl])
          · refine Finset.prod_congr rfl fun c' hc' => ?_
            have hne : c'.val ≠ c.val := fun h => (Finset.mem_erase.mp hc').1 (Fin.ext h)
            exact congrArg (linVal (pMin c') (pNone c') (qbar c') n) (by dsimp only [stOf, stOf1, Sv]; rw [ite_eq_right hne, hos1p])
        dsimp only [Ψ]; cases hos : S.os1 c.val with
        | none =>
          refine (le_of_eq (tsum_congr fun ar' => ?_)).trans (hstep_os1 (some w) fun u hu => by cases hu; exact ⟨hwm, rfl⟩)
          by_cases har' : fullArenaPMF S_p ar' = 0; · simp only [har', zero_mul]
          dsimp only [Φ]; rw [(fullArenaPMF_low_props S_p ar' har').2, hos1p, hos]
        | some wOld =>
          by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true
          · dsimp only; rw [ite_eq_left hsh]
            have : ∀ ar', fullArenaPMF S_p ar' * Φ w ar' = 0 := fun ar' => by
              by_cases har' : fullArenaPMF S_p ar' = 0; · simp only [har', zero_mul]
              dsimp only [Φ]; rw [(fullArenaPMF_low_props S_p ar' har').2, hos1p, hos]; dsimp only; rw [ite_eq_left hsh, mul_zero]
            rw [tsum_congr this, tsum_zero]
          · dsimp only; rw [ite_eq_right hsh]
            refine (le_of_eq (tsum_congr fun ar' => ?_)).trans (hstep_os1 none fun _ h => by cases h)
            by_cases har' : fullArenaPMF S_p ar' = 0; · simp only [har', zero_mul]
            dsimp only [Φ]; rw [(fullArenaPMF_low_props S_p ar' har').2, hos1p, hos]; dsimp only; rw [ite_eq_right hsh]
      · intro p_W hpW_supp ⟨a_t, b_t, ha0, ha1, hb1, halpha_le, hb_le, hpt⟩
        let b_t' : ℝ := max 1 (b_t / G.K 2)
        have hb'_ge1 : 1 ≤ b_t' := le_max_left _ _
        have hbt'_K2_ge : b_t ≤ b_t' * G.K 2 := by
          dsimp only [b_t']
          calc b_t = (b_t / G.K 2) * G.K 2 := (div_mul_cancel₀ b_t hK2_pos.ne').symm
            _ ≤ max 1 (b_t / G.K 2) * G.K 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hK2_pos.le
        have hbt'_K2_le : b_t' * G.K 2 ≤ G.K_span * a_t := by
          dsimp only [b_t']; rw [max_mul_of_nonneg _ _ hK2_pos.le, one_mul, div_mul_cancel₀ b_t hK2_pos.ne']
          refine max_le ?_ hb_le
          calc G.K 2 = G.K_span * (1 / G.alpha) := by rw [hKspan_eq]; field_simp [halpha_pos.ne']
            _ ≤ G.K_span * a_t := mul_le_mul_of_nonneg_left halpha_le hKspan_pos.le
        have hcos_eq : ∀ (c : Fin (2 ^ (cfg.desc 1).a)) (f : (Fin cfg.m → ℤ) → ℝ),
            (∑' w, if towerCoset cfg 1 w = c.val then pmfR p_W w * f w else 0) =
            ∑' u : {u : Fin cfg.m → ℤ // cfg.lvlMem 1 u},
              let wu := fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j
              pmfR p_W wu * f wu := fun c f => by
          have hsub : (∑' w, if towerCoset cfg 1 w = c.val then pmfR p_W w * f w else 0) =
              ∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w ∧ towerCoset cfg 1 w = c.val}, pmfR p_W w.val * f w.val := by
            rw [← tsum_subtype_eq_of_zero_outside (fun w => cfg.lvlMem 2 w ∧ towerCoset cfg 1 w = c.val)
              (fun w => if towerCoset cfg 1 w = c.val then pmfR p_W w * f w else 0)
              (fun w hw => by
                by_cases hc : towerCoset cfg 1 w = c.val
                · refine ⟨hpW_supp w fun h0 => hw (by rw [hc, ite_eq_left rfl, show pmfR p_W w = 0 by unfold pmfR; rw [h0, ENNReal.toReal_zero], zero_mul]), hc⟩
                · exact absurd (ite_eq_right hc) hw)]
            exact tsum_congr fun w => by rw [ite_eq_left w.2.2]
          rw [hsub]
          let e : {u : Fin cfg.m → ℤ // cfg.lvlMem 1 u} ≃ {w : Fin cfg.m → ℤ // cfg.lvlMem 2 w ∧ towerCoset cfg 1 w = c.val} :=
            Equiv.ofBijective (fun u => ⟨fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j, G.hrep_shift 1 (by decide) (by omega) c u⟩)
              ⟨fun u1 u2 he => Subtype.ext (funext fun j => by
                  have hj := congrFun (congrArg Subtype.val he) j; dsimp only at hj; omega),
               fun ⟨w, hwm, hwc⟩ => by
                  obtain ⟨u, hu, _⟩ := G.hcos_rep 1 (by decide) (by omega) c w hwm hwc
                  exact ⟨u, Subtype.ext (funext fun j => (hu j).symm)⟩⟩
          exact (e.tsum_eq fun w => pmfR p_W w.val * f w.val).symm
        let pAct : Fin (2 ^ (cfg.desc 1).a) → ℝ := fun c => ∑' w, if towerCoset cfg 1 w = c.val then pmfR p_W w else 0
        let sNone : Fin (2 ^ (cfg.desc 1).a) → ℝ := fun c => ∑' w, if towerCoset cfg 1 w = c.val then pmfR p_W w * (qHit c w / G.K_span) else 0
        let rAct : Fin (2 ^ (cfg.desc 1).a) → ℝ := fun c =>
          match S.os1 c.val with
          | none => 0
          | some wOld => ∑' w, if towerCoset cfg 1 w = c.val then pmfR p_W w * (if isShort (fun j => (w j + wOld j) / 2) then 1 else 0) else 0
        have hpAct_eq : ∀ c, pAct c = ∑' u : {u : Fin cfg.m → ℤ // cfg.lvlMem 1 u}, pmfR p_W (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j) := fun c => by
          have := hcos_eq c (fun _ => 1); simpa only [mul_one] using this
        have hq_summ : ∀ c, Summable (fun u : {u : Fin cfg.m → ℤ // cfg.lvlMem 1 u} =>
            gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / G.Z 1) := fun c =>
          (G.idealCoset1_summable c).div_const _
        have hpW_u_summ : ∀ c, Summable (fun u : {u : Fin cfg.m → ℤ // cfg.lvlMem 1 u} =>
            pmfR p_W (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) := fun c =>
          ((hq_summ c).mul_left b_t).of_nonneg_of_le (fun _ => pmfR_nonneg _ _)
            (fun u => (hpt ⟨_, (G.hrep_shift 1 (by decide) (by omega) c u).1⟩).2)
        have hq_tsum : ∀ c, (∑' u : {u : Fin cfg.m → ℤ // cfg.lvlMem 1 u},
            gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / G.Z 1) = qc c := fun c => by
          dsimp only [qc, qc1]; rw [tsum_div_const]
        have hpAct_lo : ∀ c, pMin c ≤ pAct c := fun c => by
          rw [hpAct_eq]
          calc pMin c = (1 / G.alpha) * qc c := by dsimp only [pMin, pMin1]; ring
            _ ≤ a_t * qc c := mul_le_mul_of_nonneg_right halpha_le (hqc_pos c).le
            _ = ∑' u : {u : Fin cfg.m → ℤ // cfg.lvlMem 1 u}, a_t * (gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / G.Z 1) := by
                rw [tsum_mul_left, hq_tsum]
            _ ≤ _ := ((hq_summ c).mul_left a_t).tsum_le_tsum (fun u => (hpt ⟨_, (G.hrep_shift 1 (by decide) (by omega) c u).1⟩).1) (hpW_u_summ c)
        have hpAct_hi_bt : ∀ c, pAct c ≤ b_t * qc c := fun c => by
          rw [hpAct_eq]
          calc _ ≤ ∑' u : {u : Fin cfg.m → ℤ // cfg.lvlMem 1 u}, b_t * (gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / G.Z 1) :=
                (hpW_u_summ c).tsum_le_tsum (fun u => (hpt ⟨_, (G.hrep_shift 1 (by decide) (by omega) c u).1⟩).2) ((hq_summ c).mul_left b_t)
            _ = b_t * qc c := by rw [tsum_mul_left, hq_tsum]
        have hpAct_hi : ∀ c, pAct c ≤ b_t' * pNone c := fun c => by
          calc pAct c ≤ b_t * qc c := hpAct_hi_bt c
            _ ≤ (b_t' * G.K 2) * qc c := mul_le_mul_of_nonneg_right hbt'_K2_ge (hqc_pos c).le
            _ = b_t' * pNone c := by dsimp only [pNone, pNone1]; ring
        have hsum1 : ∑ c, pAct c = 1 := sum_coset_real_eq_one G.hValid (l := 1) (by decide) (by omega) p_W
        have hst_bds : ∀ c q0, stOf S.os1 c = some q0 → 0 ≤ q0 ∧ q0 ≤ 1 := fun c q0 hst => by
          dsimp only [stOf, stOf1] at hst; cases hos : S.os1 c.val with
          | none => rw [hos] at hst; cases hst
          | some wOld =>
            rw [hos] at hst; simp only [Option.map_some, Option.some.injEq] at hst; rw [← hst]
            exact ⟨div_nonneg (hqHit_bds c wOld).1 hKspan_pos.le, (div_le_one hKspan_pos).mpr ((hqHit_bds c wOld).2.trans hKspan_ge1)⟩
        have hsNone_ge : ∀ c, stOf S.os1 c = none → b_t' * pNone c * qbar c ≤ sNone c := fun c _ => by
          dsimp only [sNone]; rw [hcos_eq]
          have h1_s := (hqIdeal_summ c).mul_left (a_t * qc c / G.K_span)
          have h2_s : Summable (fun u : {u : Fin cfg.m → ℤ // cfg.lvlMem 1 u} =>
              pmfR p_W (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j) *
                (qHit c (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j) / G.K_span)) :=
            (hpW_u_summ c).of_nonneg_of_le
              (fun u => mul_nonneg (pmfR_nonneg _ _) (div_nonneg (hqHit_bds c _).1 hKspan_pos.le))
              (fun u => mul_le_of_le_one_right (pmfR_nonneg _ _) ((div_le_one hKspan_pos).mpr ((hqHit_bds c _).2.trans hKspan_ge1)))
          calc b_t' * pNone c * qbar c = (b_t' * G.K 2) * qc c * qbar c := by dsimp only [pNone, pNone1]; ring
            _ ≤ (G.K_span * a_t) * qc c * (qIdeal c / G.K_span ^ 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbt'_K2_le (hqc_pos c).le) (hqbar_bds c).1
            _ = (a_t * qc c / G.K_span) * qIdeal c := by field_simp [hKspan_pos.ne']
            _ = ∑' u : {u : Fin cfg.m → ℤ // cfg.lvlMem 1 u}, (a_t * qc c / G.K_span) * ((gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / (G.Z 1 * qc c)) * qHit c (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) := by
                dsimp only [qIdeal, qIdeal1, qHit, qHit1]; rw [tsum_mul_left]
            _ ≤ _ := h1_s.tsum_le_tsum (fun u => by
                have hu := (hpt ⟨_, (G.hrep_shift 1 (by decide) (by omega) c u).1⟩).1
                have heq : (a_t * qc c / G.K_span) * ((gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / (G.Z 1 * qc c)) * qHit c (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) =
                    (a_t * (gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / G.Z 1)) * (qHit c (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j) / G.K_span) := by
                  field_simp [(hqc_pos c).ne', hKspan_pos.ne']
                rw [heq]; exact mul_le_mul_of_nonneg_right hu (div_nonneg (hqHit_bds c _).1 hKspan_pos.le)) h2_s
        have hrAct_ge : ∀ c q0, stOf S.os1 c = some q0 → pAct c * q0 ≤ rAct c := fun c q0 hst => by
          dsimp only [stOf, stOf1] at hst; cases hos : S.os1 c.val with
          | none => rw [hos] at hst; cases hst
          | some wOld =>
            rw [hos] at hst; simp only [Option.map_some, Option.some.injEq] at hst; rw [← hst]
            dsimp only [rAct]; rw [hos]; dsimp only; rw [hcos_eq]
            have h1_s := (hqHit_summ c wOld).mul_left (a_t * qc c)
            have h2_s : Summable (fun u : {u : Fin cfg.m → ℤ // cfg.lvlMem 1 u} =>
                pmfR p_W (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j) *
                  (if isShort (fun j => ((G.rep 1 (by decide) (by omega) c j + 2 * u.val j) + wOld j) / 2) then (1 : ℝ) else 0)) :=
              (hpW_u_summ c).of_nonneg_of_le
                (fun u => mul_nonneg (pmfR_nonneg _ _) (by
                  by_cases hsh : isShort (fun j => ((G.rep 1 (by decide) (by omega) c j + 2 * u.val j) + wOld j) / 2) = true
                  · rw [ite_eq_left hsh]; exact zero_le_one
                  · rw [ite_eq_right hsh]))
                (fun u => mul_le_of_le_one_right (pmfR_nonneg _ _) (by
                  by_cases hsh : isShort (fun j => ((G.rep 1 (by decide) (by omega) c j + 2 * u.val j) + wOld j) / 2) = true
                  · rw [ite_eq_left hsh]
                  · rw [ite_eq_right hsh]; exact zero_le_one))
            calc pAct c * (qHit c wOld / G.K_span)
                ≤ (b_t * qc c) * (qHit c wOld / G.K_span) := mul_le_mul_of_nonneg_right (hpAct_hi_bt c) (div_nonneg (hqHit_bds c wOld).1 hKspan_pos.le)
              _ ≤ ((G.K_span * a_t) * qc c) * (qHit c wOld / G.K_span) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb_le (hqc_pos c).le) (div_nonneg (hqHit_bds c wOld).1 hKspan_pos.le)
              _ = (a_t * qc c) * qHit c wOld := by field_simp [hKspan_pos.ne']
              _ = ∑' u : {u : Fin cfg.m → ℤ // cfg.lvlMem 1 u}, (a_t * qc c) * (if isShort (fun j => ((G.rep 1 (by decide) (by omega) c j + 2 * u.val j) + wOld j) / 2) then gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / (G.Z 1 * qc c) else 0) := by
                  dsimp only [qHit, qHit1]; rw [tsum_mul_left]
              _ ≤ _ := h1_s.tsum_le_tsum (fun u => by
                  by_cases hsh : isShort (fun j => ((G.rep 1 (by decide) (by omega) c j + 2 * u.val j) + wOld j) / 2) = true
                  · rw [ite_eq_left hsh, ite_eq_left hsh]
                    have hu := (hpt ⟨_, (G.hrep_shift 1 (by decide) (by omega) c u).1⟩).1
                    have heq : (a_t * qc c) * (gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / (G.Z 1 * qc c)) =
                        a_t * (gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / G.Z 1) := by
                      field_simp [(hqc_pos c).ne']
                    rw [heq, mul_one]; exact hu
                  · rw [ite_eq_right hsh, ite_eq_right hsh, mul_zero, mul_zero]) h2_s
        have hval_pos : ∀ c : Fin (2 ^ (cfg.desc 1).a), 0 < linVal (pMin c) (pNone c) (qbar c) n (stOf S.os1 c) := fun c => by
          obtain ⟨hg, hgf, _, _, hB⟩ := lin_invariants (hpMin_pos c) (hpMin_le c) (hpNone_half c) (hqbar_bds c).1 (hqbar_bds c).2 n
          cases hsc : stOf S.os1 c with
          | none => exact lt_of_lt_of_le hg hgf
          | some q0 =>
            have hdiff := linA_sub_linB (pMin c) (pNone c) (qbar c) n
            have hpow : 0 < (1 - pMin c) ^ n := pow_pos (by linarith only [hpMin_le c, hpNone_half c]) n
            dsimp only [linVal]; nlinarith only [hdiff, hpow, hB, (hst_bds c q0 hsc).2]
        have hpart : (∑' w, p_W w * Ψ w) = ∑ c : Fin (2 ^ (cfg.desc 1).a), ∑' w, (if towerCoset cfg 1 w = c.val then p_W w else 0) * Ψ w := by
          rw [← ennreal_tsum_sum]; refine tsum_congr fun w => ?_
          have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 1) (by omega) w
          rw [Finset.sum_eq_single ⟨towerCoset cfg 1 w, hc_lt⟩
            (fun c _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm)), zero_mul])
            (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
        have hcos_eval : ∀ c : Fin (2 ^ (cfg.desc 1).a),
            (∑' w, (if towerCoset cfg 1 w = c.val then p_W w else 0) * Ψ w) ≤
              ENNReal.ofReal ((match stOf S.os1 c with
                | none => (pAct c * linA (pMin c) (pNone c) (qbar c) n - sNone c * linB (pMin c) (pNone c) (qbar c) n) / linF0 (pMin c) (pNone c) (qbar c) n
                | some q0 => (pAct c - rAct c) * linF0 (pMin c) (pNone c) (qbar c) n / (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * q0)) *
                ∏ c' : Fin (2 ^ (cfg.desc 1).a), linVal (pMin c') (pNone c') (qbar c') n (stOf S.os1 c')) := fun c => by
          let rest := ∏ c' ∈ Finset.univ.erase c, linVal (pMin c') (pNone c') (qbar c') n (stOf S.os1 c')
          have hrest_nn : 0 ≤ rest := Finset.prod_nonneg fun c' _ => (hval_pos c').le
          have hprod_split : (∏ c' : Fin (2 ^ (cfg.desc 1).a), linVal (pMin c') (pNone c') (qbar c') n (stOf S.os1 c')) =
              linVal (pMin c) (pNone c) (qbar c) n (stOf S.os1 c) * rest := (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)).symm
          obtain ⟨hg, hgf, hfA, _, hB⟩ := lin_invariants (hpMin_pos c) (hpMin_le c) (hpNone_half c) (hqbar_bds c).1 (hqbar_bds c).2 n
          have hf0_pos : 0 < linF0 (pMin c) (pNone c) (qbar c) n := lt_of_lt_of_le hg hgf
          have hp_s : Summable (fun w => if towerCoset cfg 1 w = c.val then pmfR p_W w else 0) :=
            (pmfR_summable p_W).of_nonneg_of_le
              (fun w => by by_cases hc : towerCoset cfg 1 w = c.val; · rw [ite_eq_left hc]; exact pmfR_nonneg p_W w
                           · rw [ite_eq_right hc])
              (fun w => by by_cases hc : towerCoset cfg 1 w = c.val; · rw [ite_eq_left hc]
                           · rw [ite_eq_right hc]; exact pmfR_nonneg p_W w)
          cases hos : S.os1 c.val with
          | none =>
            have hst_n : stOf S.os1 c = none := by dsimp only [stOf, stOf1]; rw [hos]; rfl
            rw [hst_n]
            have hterm_eq : ∀ w, (if towerCoset cfg 1 w = c.val then p_W w else 0) * Ψ w =
                ENNReal.ofReal ((if towerCoset cfg 1 w = c.val then pmfR p_W w * (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * (qHit c w / G.K_span)) else 0) * rest) := fun w => by
              by_cases hc : towerCoset cfg 1 w = c.val
              · have hcf : (⟨towerCoset cfg 1 w, towerCoset_lt G.hValid (by decide) (by omega) w⟩ : Fin (2 ^ (cfg.desc 1).a)) = c := Fin.ext hc
                rw [ite_eq_left hc, ite_eq_left hc, ← pmfR_ofReal p_W w]; dsimp only [Ψ]; rw [hcf, hc, hos]; dsimp only [linVal]
                rw [← ENNReal.ofReal_mul (pmfR_nonneg p_W w)]; exact congrArg ENNReal.ofReal (by dsimp only [rest, linVal]; ring)
              · simp only [hc, ↓reduceIte, zero_mul, ENNReal.ofReal_zero]
            have hq_nn : ∀ w, 0 ≤ if towerCoset cfg 1 w = c.val then pmfR p_W w * (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * (qHit c w / G.K_span)) else 0 := fun w => by
              by_cases hc : towerCoset cfg 1 w = c.val
              · rw [ite_eq_left hc]
                have hq01 : qHit c w / G.K_span ≤ 1 := (div_le_one hKspan_pos).mpr ((hqHit_bds c w).2.trans hKspan_ge1)
                have hdiff := linA_sub_linB (pMin c) (pNone c) (qbar c) n
                have hpow : 0 < (1 - pMin c) ^ n := pow_pos (by linarith only [hpMin_le c, hpNone_half c]) n
                exact mul_nonneg (pmfR_nonneg p_W w) (by nlinarith only [hdiff, hpow, hB, hq01])
              · rw [ite_eq_right hc]
            have hAB_s := (hp_s.mul_right (linA (pMin c) (pNone c) (qbar c) n)).of_nonneg_of_le hq_nn fun w => by
              by_cases hc : towerCoset cfg 1 w = c.val
              · rw [ite_eq_left hc, ite_eq_left hc]
                have hq00 : 0 ≤ qHit c w / G.K_span := div_nonneg (hqHit_bds c w).1 hKspan_pos.le
                exact mul_le_mul_of_nonneg_left (by nlinarith only [hB, hq00]) (pmfR_nonneg p_W w)
              · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
            rw [tsum_congr hterm_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun w => mul_nonneg (hq_nn w) hrest_nn) (hAB_s.mul_right rest)]
            refine le_of_eq (congrArg ENNReal.ofReal ?_)
            rw [tsum_mul_right, hprod_split]
            have hlhs : (∑' w, if towerCoset cfg 1 w = c.val then pmfR p_W w * (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * (qHit c w / G.K_span)) else 0) =
                pAct c * linA (pMin c) (pNone c) (qbar c) n - sNone c * linB (pMin c) (pNone c) (qbar c) n := by
              have h1 := hp_s.mul_right (linA (pMin c) (pNone c) (qbar c) n)
              have h2_base : Summable (fun w => if towerCoset cfg 1 w = c.val then pmfR p_W w * (qHit c w / G.K_span) else 0) :=
                hp_s.of_nonneg_of_le
                  (fun w => by by_cases hc : towerCoset cfg 1 w = c.val
                               · rw [ite_eq_left hc]; exact mul_nonneg (pmfR_nonneg p_W w) (div_nonneg (hqHit_bds c w).1 hKspan_pos.le)
                               · rw [ite_eq_right hc])
                  (fun w => by by_cases hc : towerCoset cfg 1 w = c.val
                               · rw [ite_eq_left hc, ite_eq_left hc]; exact mul_le_of_le_one_right (pmfR_nonneg p_W w) ((div_le_one hKspan_pos).mpr ((hqHit_bds c w).2.trans hKspan_ge1))
                               · rw [ite_eq_right hc, ite_eq_right hc])
              have h2 := h2_base.mul_right (linB (pMin c) (pNone c) (qbar c) n)
              have heq_f : ∀ w, (if towerCoset cfg 1 w = c.val then pmfR p_W w * (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * (qHit c w / G.K_span)) else 0) =
                  (if towerCoset cfg 1 w = c.val then pmfR p_W w else 0) * linA (pMin c) (pNone c) (qbar c) n -
                  (if towerCoset cfg 1 w = c.val then pmfR p_W w * (qHit c w / G.K_span) else 0) * linB (pMin c) (pNone c) (qbar c) n := fun w => by
                by_cases hc : towerCoset cfg 1 w = c.val <;> [rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]; rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]] <;> ring
              rw [tsum_congr heq_f, h1.tsum_sub h2, tsum_mul_right, tsum_mul_right]
            rw [hlhs, hst_n]; dsimp only [linVal]
            field_simp [hf0_pos.ne']
          | some wOld =>
            have hst_s : stOf S.os1 c = some (qHit c wOld / G.K_span) := by dsimp only [stOf, stOf1]; rw [hos]; rfl
            rw [hst_s]
            have hterm_eq : ∀ w, (if towerCoset cfg 1 w = c.val then p_W w else 0) * Ψ w =
                ENNReal.ofReal ((if towerCoset cfg 1 w = c.val then pmfR p_W w * (if isShort (fun j => (w j + wOld j) / 2) then 0 else 1) else 0) * (linF0 (pMin c) (pNone c) (qbar c) n * rest)) := fun w => by
              by_cases hc : towerCoset cfg 1 w = c.val
              · have hcf : (⟨towerCoset cfg 1 w, towerCoset_lt G.hValid (by decide) (by omega) w⟩ : Fin (2 ^ (cfg.desc 1).a)) = c := Fin.ext hc
                rw [ite_eq_left hc, ite_eq_left hc, ← pmfR_ofReal p_W w]; dsimp only [Ψ]; rw [hcf, hc, hos]; dsimp only
                by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true
                · simp only [hsh, ↓reduceIte, mul_zero, zero_mul, ENNReal.ofReal_zero]
                · simp only [hsh, Bool.false_eq_true, ↓reduceIte, mul_one, ← ENNReal.ofReal_mul (pmfR_nonneg p_W w)]; rfl
              · simp only [hc, ↓reduceIte, zero_mul, ENNReal.ofReal_zero]
            have hmiss_nn : ∀ w, 0 ≤ if towerCoset cfg 1 w = c.val then pmfR p_W w * (if isShort (fun j => (w j + wOld j) / 2) then (0 : ℝ) else 1) else 0 := fun w => by
              by_cases hc : towerCoset cfg 1 w = c.val
              · rw [ite_eq_left hc]
                by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true
                · rw [ite_eq_left hsh, mul_zero]
                · rw [ite_eq_right hsh, mul_one]; exact pmfR_nonneg p_W w
              · rw [ite_eq_right hc]
            have hmiss_s : Summable (fun w => if towerCoset cfg 1 w = c.val then pmfR p_W w * (if isShort (fun j => (w j + wOld j) / 2) then (0 : ℝ) else 1) else 0) :=
              hp_s.of_nonneg_of_le hmiss_nn fun w => by
                by_cases hc : towerCoset cfg 1 w = c.val
                · rw [ite_eq_left hc, ite_eq_left hc]
                  by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true
                  · rw [ite_eq_left hsh, mul_zero]; exact pmfR_nonneg p_W w
                  · rw [ite_eq_right hsh, mul_one]
                · rw [ite_eq_right hc, ite_eq_right hc]
            have hhit_s : Summable (fun w => if towerCoset cfg 1 w = c.val then pmfR p_W w * (if isShort (fun j => (w j + wOld j) / 2) then (1 : ℝ) else 0) else 0) :=
              hp_s.of_nonneg_of_le (fun w => by
                  by_cases hc : towerCoset cfg 1 w = c.val
                  · rw [ite_eq_left hc]
                    by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true
                    · rw [ite_eq_left hsh, mul_one]; exact pmfR_nonneg p_W w
                    · rw [ite_eq_right hsh, mul_zero]
                  · rw [ite_eq_right hc])
                (fun w => by
                  by_cases hc : towerCoset cfg 1 w = c.val
                  · rw [ite_eq_left hc, ite_eq_left hc]
                    by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true
                    · rw [ite_eq_left hsh, mul_one]
                    · rw [ite_eq_right hsh, mul_zero]; exact pmfR_nonneg p_W w
                  · rw [ite_eq_right hc, ite_eq_right hc])
            rw [tsum_congr hterm_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun w => mul_nonneg (hmiss_nn w) (mul_nonneg hf0_pos.le hrest_nn)) (hmiss_s.mul_right _)]
            refine le_of_eq (congrArg ENNReal.ofReal ?_)
            rw [tsum_mul_right, hprod_split]
            have hlhs : (∑' w, if towerCoset cfg 1 w = c.val then pmfR p_W w * (if isShort (fun j => (w j + wOld j) / 2) then 0 else 1) else 0) = pAct c - rAct c := by
              dsimp only [rAct]; rw [hos]
              have heq_f : ∀ w, (if towerCoset cfg 1 w = c.val then pmfR p_W w * (if isShort (fun j => (w j + wOld j) / 2) then 0 else 1) else 0) =
                  (if towerCoset cfg 1 w = c.val then pmfR p_W w else 0) -
                  (if towerCoset cfg 1 w = c.val then pmfR p_W w * (if isShort (fun j => (w j + wOld j) / 2) then 1 else 0) else 0) := fun w => by
                by_cases hc : towerCoset cfg 1 w = c.val <;> by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true <;> simp only [hc, hsh, ↓reduceIte, Bool.false_eq_true, mul_zero, mul_one, sub_zero, sub_self]
              rw [tsum_congr heq_f, hp_s.tsum_sub hhit_s]
            rw [hlhs, hst_s]
            have hden_pos : 0 < linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * (qHit c wOld / G.K_span) := by
              have h := hval_pos c; dsimp only [linVal] at h; rwa [hst_s] at h
            dsimp only [linVal]
            have hden2 : linA (pMin c) (pNone c) (qbar c) n * G.K_span - linB (pMin c) (pNone c) (qbar c) n * qHit c wOld ≠ 0 := by
              have h1 : (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * (qHit c wOld / G.K_span)) * G.K_span =
                  linA (pMin c) (pNone c) (qbar c) n * G.K_span - linB (pMin c) (pNone c) (qbar c) n * qHit c wOld := by
                field_simp [hKspan_pos.ne']
              rw [← h1]; exact (mul_pos hden_pos hKspan_pos).ne'
            field_simp [hden_pos.ne', hKspan_pos.ne', hden2]
        have hstep_nn : ∀ c : Fin (2 ^ (cfg.desc 1).a), 0 ≤
            (match stOf S.os1 c with
             | none => (pAct c * linA (pMin c) (pNone c) (qbar c) n - sNone c * linB (pMin c) (pNone c) (qbar c) n) / linF0 (pMin c) (pNone c) (qbar c) n
             | some q0 => (pAct c - rAct c) * linF0 (pMin c) (pNone c) (qbar c) n / (linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * q0)) *
            ∏ c' : Fin (2 ^ (cfg.desc 1).a), linVal (pMin c') (pNone c') (qbar c') n (stOf S.os1 c') := fun c => by
          have hprod_nn : 0 ≤ ∏ c' : Fin (2 ^ (cfg.desc 1).a), linVal (pMin c') (pNone c') (qbar c') n (stOf S.os1 c') :=
            Finset.prod_nonneg fun c' _ => (hval_pos c').le
          obtain ⟨hg, hgf, _, _, hB⟩ := lin_invariants (hpMin_pos c) (hpMin_le c) (hpNone_half c) (hqbar_bds c).1 (hqbar_bds c).2 n
          have hf0_pos : 0 < linF0 (pMin c) (pNone c) (qbar c) n := lt_of_lt_of_le hg hgf
          refine mul_nonneg ?_ hprod_nn
          have hp_s : Summable (fun w => if towerCoset cfg 1 w = c.val then pmfR p_W w else 0) :=
            (pmfR_summable p_W).of_nonneg_of_le
              (fun w => by by_cases hc : towerCoset cfg 1 w = c.val; · rw [ite_eq_left hc]; exact pmfR_nonneg p_W w
                           · rw [ite_eq_right hc])
              (fun w => by by_cases hc : towerCoset cfg 1 w = c.val; · rw [ite_eq_left hc]
                           · rw [ite_eq_right hc]; exact pmfR_nonneg p_W w)
          cases hsc : stOf S.os1 c with
          | none =>
            have hs_le : sNone c ≤ pAct c := by
              dsimp only [sNone, pAct]
              exact (hp_s.of_nonneg_of_le
                (fun w => by by_cases hc : towerCoset cfg 1 w = c.val
                             · rw [ite_eq_left hc]; exact mul_nonneg (pmfR_nonneg p_W w) (div_nonneg (hqHit_bds c w).1 hKspan_pos.le)
                             · rw [ite_eq_right hc])
                (fun w => by by_cases hc : towerCoset cfg 1 w = c.val
                             · rw [ite_eq_left hc, ite_eq_left hc]; exact mul_le_of_le_one_right (pmfR_nonneg p_W w) ((div_le_one hKspan_pos).mpr ((hqHit_bds c w).2.trans hKspan_ge1))
                             · rw [ite_eq_right hc, ite_eq_right hc])).tsum_le_tsum
                (fun w => by by_cases hc : towerCoset cfg 1 w = c.val
                             · rw [ite_eq_left hc, ite_eq_left hc]; exact mul_le_of_le_one_right (pmfR_nonneg p_W w) ((div_le_one hKspan_pos).mpr ((hqHit_bds c w).2.trans hKspan_ge1))
                             · rw [ite_eq_right hc, ite_eq_right hc]) hp_s
            have hdiff := linA_sub_linB (pMin c) (pNone c) (qbar c) n
            have hpow : 0 < (1 - pMin c) ^ n := pow_pos (by linarith only [hpMin_le c, hpNone_half c]) n
            exact div_nonneg (by nlinarith only [hs_le, hdiff, hpow, hB, (show 0 ≤ pAct c from tsum_nonneg fun w => by
              by_cases hc : towerCoset cfg 1 w = c.val
              · rw [ite_eq_left hc]; exact pmfR_nonneg p_W w
              · rw [ite_eq_right hc])]) hf0_pos.le
          | some q0 =>
            have hden_pos : 0 < linA (pMin c) (pNone c) (qbar c) n - linB (pMin c) (pNone c) (qbar c) n * q0 := by
              have h := hval_pos c; dsimp only [linVal] at h; rwa [hsc] at h
            have hr_le : rAct c ≤ pAct c := by
              dsimp only [stOf, stOf1] at hsc; cases hos : S.os1 c.val with
              | none => rw [hos] at hsc; cases hsc
              | some wOld =>
                dsimp only [rAct, pAct]; rw [hos]; dsimp only
                exact (hp_s.of_nonneg_of_le
                  (fun w => by by_cases hc : towerCoset cfg 1 w = c.val
                               · rw [ite_eq_left hc]
                                 by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true
                                 · rw [ite_eq_left hsh, mul_one]; exact pmfR_nonneg p_W w
                                 · rw [ite_eq_right hsh, mul_zero]
                               · rw [ite_eq_right hc])
                  (fun w => by by_cases hc : towerCoset cfg 1 w = c.val
                               · rw [ite_eq_left hc, ite_eq_left hc]
                                 by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true
                                 · rw [ite_eq_left hsh, mul_one]
                                 · rw [ite_eq_right hsh, mul_zero]; exact pmfR_nonneg p_W w
                               · rw [ite_eq_right hc, ite_eq_right hc])).tsum_le_tsum
                  (fun w => by by_cases hc : towerCoset cfg 1 w = c.val
                               · rw [ite_eq_left hc, ite_eq_left hc]
                                 by_cases hsh : isShort (fun j => (w j + wOld j) / 2) = true
                                 · rw [ite_eq_left hsh, mul_one]
                                 · rw [ite_eq_right hsh, mul_zero]; exact pmfR_nonneg p_W w
                               · rw [ite_eq_right hc, ite_eq_right hc]) hp_s
            exact div_nonneg (mul_nonneg (sub_nonneg.mpr hr_le) hf0_pos.le) hden_pos.le
        exact (le_of_eq hpart).trans ((Finset.sum_le_sum fun c _ => hcos_eval c).trans
          ((le_of_eq (ENNReal.ofReal_sum_of_nonneg fun c _ => hstep_nn c).symm).trans
            (ENNReal.ofReal_le_ofReal (lvl1_linear_prod_step pMin pNone qbar pAct sNone rAct (stOf S.os1) n b_t' hb'_ge1
              hpMin_pos hpMin_le hpNone_half (fun c => (hqbar_bds c).1) (fun c => (hqbar_bds c).2)
              hpAct_lo hpAct_hi hsum1 hst_bds hsNone_ge hrAct_ge))))
  -- Combine `idealWarmup 2` and `hl1` (1-FIFO: no `warm3`!)
  have hrun_le : (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * (if r.hit = false then (1 : ℝ≥0∞) else 0)) ≤
      ENNReal.ofReal (∏ c : Fin (2 ^ (cfg.desc 1).a), linF0 (pMin c) (pNone c) (qbar c) (cfg.n1Outer * cfg.n1Inner)) := by
    let B1 := ENNReal.ofReal (∏ c : Fin (2 ^ (cfg.desc 1).a), linVal (pMin c) (pNone c) (qbar c) (cfg.n1Outer * cfg.n1Inner) (stOf (fun _ => none) c))
    have hprod_eq : (∏ c : Fin (2 ^ (cfg.desc 1).a), linVal (pMin c) (pNone c) (qbar c) (cfg.n1Outer * cfg.n1Inner) (stOf (fun _ => none) c)) =
        ∏ c : Fin (2 ^ (cfg.desc 1).a), linF0 (pMin c) (pNone c) (qbar c) (cfg.n1Outer * cfg.n1Inner) := rfl
    rw [← hprod_eq]
    have hstep_w2 : ∀ t (S : FullSkel cfg), G.fullSkelValid S → (∀ c, S.os1 c = none) →
        (∑' ar, fullArenaPMF S ar * ∑' w2, G.idealWarmup 2 t ar w2 * ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar r1 * (if r1.hit = false then (1 : ℝ≥0∞) else 0)) ≤ B1 := fun t => by
      induction t with
      | zero =>
        intro S hS ho1; unfold idealWarmup
        have hrew : ∀ ar, (∑' w2, PMF.pure (⟨0, ar, 0, 0, 0⟩ : IdealRes cfg.m) w2 * ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar r1 * (if r1.hit = false then (1 : ℝ≥0∞) else 0)) =
            ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) ar r1 * (if r1.hit = false then (1 : ℝ≥0∞) else 0) := fun ar => by
          rw [tsum_eq_single _ (fun w2 hw => by rw [PMF.pure_apply_of_ne _ _ hw, zero_mul]), PMF.pure_apply_self, one_mul]
        rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hrew ar)]
        have h := hl1 (cfg.n1Outer * cfg.n1Inner) S hS
        rwa [show S.os1 = fun _ => none from funext ho1] at h
      | succ t ih =>
        intro S hS ho1
        let Ψ_t := fun ar1 => ∑' w2, G.idealWarmup 2 t ar1 w2 * ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar r1 * (if r1.hit = false then (1 : ℝ≥0∞) else 0)
        have hfold_w : ∀ ar, (∑' w2, G.idealWarmup 2 (t + 1) ar w2 * ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar r1 * (if r1.hit = false then (1 : ℝ≥0∞) else 0)) =
            ∑' s, G.idealSupplyOne 2 ar s * Ψ_t s.ar := fun ar => by
          unfold idealWarmup; classical
          trans (∑' w2 : IdealRes cfg.m, ∑' s : IdealRes cfg.m, G.idealSupplyOne 2 ar s *
            (((G.idealWarmup 2 t s.ar).map fun r2 => (⟨r2.w, r2.ar, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ : IdealRes cfg.m)) w2 * ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar r1 * (if r1.hit = false then (1 : ℝ≥0∞) else 0)))
          · exact tsum_congr fun w2 => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s => mul_assoc _ _ _
          rw [tsum_comm]; refine tsum_congr fun s => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 2 ar s * ·) ?_
          trans (∑' w2 : IdealRes cfg.m, ∑' r2 : IdealRes cfg.m, (if w2 = (⟨r2.w, r2.ar, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ : IdealRes cfg.m) then G.idealWarmup 2 t s.ar r2 else 0) * ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar r1 * (if r1.hit = false then (1 : ℝ≥0∞) else 0))
          · exact tsum_congr fun w2 => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]; exact tsum_congr fun r2 => by rw [tsum_eq_single (⟨r2.w, r2.ar, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ : IdealRes cfg.m) (fun w2 hw => by rw [ite_eq_right hw, zero_mul]), ite_eq_left rfl]
        rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hfold_w ar)]
        exact G.idealSupply2_eval_os1 S hS Ψ_t B1 fun S' hS' hos1' =>
          ih S' hS' fun c => (congrFun hos1' c).trans (ho1 c)
    have hrun_eq : (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * (if r.hit = false then (1 : ℝ≥0∞) else 0)) =
        ∑' ar, fullArenaPMF G.fullSkelEmpty ar * ∑' w2, G.idealWarmup 2 cfg.warm2 ar w2 * ∑' r1, G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar r1 * (if r1.hit = false then (1 : ℝ≥0∞) else 0) := by
      rw [G.fullArenaPMF_empty, tsum_eq_single (TowerArenaState.empty cfg.m) (fun ar har => by rw [PMF.pure_apply_of_ne _ _ har, zero_mul]), PMF.pure_apply_self, one_mul]
      unfold idealTowerRun; classical
      trans (∑' r : IdealRunRes cfg.m, ∑' w2 : IdealRes cfg.m, G.idealWarmup 2 cfg.warm2 (TowerArenaState.empty cfg.m) w2 *
        (((G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar).map fun r1 =>
          (⟨r1.hit, r1.ar, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m)) r * (if r.hit = false then (1 : ℝ≥0∞) else 0)))
      · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun w2 => mul_assoc _ _ _
      rw [tsum_comm]; refine tsum_congr fun w2 => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealWarmup 2 cfg.warm2 _ w2 * ·) ?_
      trans (∑' r : IdealRunRes cfg.m, ∑' r1 : IdealRunRes cfg.m, (if r = (⟨r1.hit, r1.ar, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m) then G.idealLvl1Loop (cfg.n1Outer * cfg.n1Inner) w2.ar r1 else 0) * (if r.hit = false then (1 : ℝ≥0∞) else 0))
      · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
      rw [tsum_comm]; exact tsum_congr fun r1 => by rw [tsum_eq_single _ (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]
    rw [hrun_eq]; exact hstep_w2 cfg.warm2 G.fullSkelEmpty G.fullSkelEmpty_valid (fun _ => rfl)
  refine hrun_le.trans (ENNReal.ofReal_le_ofReal ?_)
  set N := cfg.n1Outer * cfg.n1Inner
  have hN1 : 1 ≤ N := G.hN1_pos
  have hA0p : 0 < G.A0 := G.hA0_pos
  let denExp : ℝ := ((1 + G.K_span) * G.alpha / G.K_span) * ((N - 1 : ℕ) : ℝ) + 4 * (G.alpha ^ 2 / G.K_span) * G.A0
  have hD2 : 0 < denExp := by
    dsimp only [denExp]; have := Nat.cast_nonneg (α := ℝ) (N - 1); positivity
  have hfac : ∀ c : Fin (2 ^ (cfg.desc 1).a),
      linF0 (pMin c) (pNone c) (qbar c) N ≤
        Real.exp (-(qc c * qbar c * ((N - 1 : ℕ) : ℝ) ^ 2 / denExp)) := fun c => by
    refine (linF0_le_exp hN1 (hpMin_pos c) (hpMin_le c) (by linarith only [hpNone_half c]) (hqbar_bds c).1 (hqbar_bds c).2).trans (Real.exp_le_exp.mpr ?_)
    refine neg_le_neg ?_
    have hD1 : 0 < ((N - 1 : ℕ) : ℝ) * (pMin c + pNone c) + 4 := by
      have h1 := hpMin_pos c; have h2 := hpMin_le c; have h3 := Nat.cast_nonneg (α := ℝ) (N - 1)
      have h4 : 0 ≤ pMin c + pNone c := by linarith only [h1, h2]
      nlinarith only [h3, h4]
    rw [div_le_div_iff₀ hD2 hD1]
    have hqc_lo : 1 / G.A0 ≤ qc c := (hqc_bds c).1
    have hA0_hi : 1 / qc c ≤ G.A0 := (div_le_iff₀ (hqc_pos c)).mpr (by have := (div_le_iff₀ hA0p).mp hqc_lo; linarith only [this])
    have heq_den : (G.alpha / (G.K 2 * qc c)) * (((N - 1 : ℕ) : ℝ) * (pMin c + pNone c) + 4) =
        ((1 + G.K_span) * G.alpha / G.K_span) * ((N - 1 : ℕ) : ℝ) + 4 * (G.alpha ^ 2 / G.K_span) * (1 / qc c) := by
      dsimp only [pMin, pMin1, pNone, pNone1]; rw [hKspan_eq]
      field_simp [(hqc_pos c).ne', halpha_pos.ne', hK2_pos.ne']; ring
    have hden_le : (G.alpha / (G.K 2 * qc c)) * (((N - 1 : ℕ) : ℝ) * (pMin c + pNone c) + 4) ≤ denExp := by
      rw [heq_den]; dsimp only [denExp]
      have hfac_nn : 0 ≤ 4 * (G.alpha ^ 2 / G.K_span) := by positivity
      nlinarith only [hA0_hi, hfac_nn]
    have hnum_eq : qbar c * pNone c * pMin c * ((N - 1 : ℕ) : ℝ) ^ 2 =
        ((G.K 2 * qc c) / G.alpha) * (qc c * qbar c * ((N - 1 : ℕ) : ℝ) ^ 2) := by
      dsimp only [pMin, pMin1, pNone, pNone1]; field_simp [halpha_pos.ne']; ring
    calc qc c * qbar c * ((N - 1 : ℕ) : ℝ) ^ 2 * (((N - 1 : ℕ) : ℝ) * (pMin c + pNone c) + 4)
        = (qbar c * pNone c * pMin c * ((N - 1 : ℕ) : ℝ) ^ 2) * ((G.alpha / (G.K 2 * qc c)) * (((N - 1 : ℕ) : ℝ) * (pMin c + pNone c) + 4)) := by
            rw [hnum_eq]; field_simp [(hqc_pos c).ne', halpha_pos.ne', hK2_pos.ne']
      _ ≤ (qbar c * pNone c * pMin c * ((N - 1 : ℕ) : ℝ) ^ 2) * denExp :=
            mul_le_mul_of_nonneg_left hden_le (mul_nonneg (mul_nonneg (mul_nonneg (hqbar_bds c).1 ((hpMin_pos c).le.trans (hpMin_le c))) (hpMin_pos c).le) (sq_nonneg _))
  have hf0_nn : ∀ c : Fin (2 ^ (cfg.desc 1).a), 0 ≤ linF0 (pMin c) (pNone c) (qbar c) N := fun c => by
    have h := lin_invariants (hpMin_pos c) (hpMin_le c) (hpNone_half c) (hqbar_bds c).1 (hqbar_bds c).2 N
    exact h.1.le.trans h.2.1
  have hprod_le : ∀ (s : Finset (Fin (2 ^ (cfg.desc 1).a))),
      (∏ c ∈ s, linF0 (pMin c) (pNone c) (qbar c) N) ≤
        ∏ c ∈ s, Real.exp (-(qc c * qbar c * ((N - 1 : ℕ) : ℝ) ^ 2 / denExp)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, le_refl]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfac a) ih (Finset.prod_nonneg fun c _ => hf0_nn c) (Real.exp_pos _).le
  calc (∏ c : Fin (2 ^ (cfg.desc 1).a), linF0 (pMin c) (pNone c) (qbar c) N)
      ≤ ∏ c : Fin (2 ^ (cfg.desc 1).a), Real.exp (-(qc c * qbar c * ((N - 1 : ℕ) : ℝ) ^ 2 / denExp)) :=
        hprod_le Finset.univ
    _ = Real.exp (-(∑ c : Fin (2 ^ (cfg.desc 1).a), qc c * qbar c) * ((N - 1 : ℕ) : ℝ) ^ 2 / denExp) := by
        rw [← Real.exp_sum]; congr 1
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]; ring
    _ ≤ Real.exp (-((G.S_ideal / G.K_span ^ 2) * ((N - 1 : ℕ) : ℝ) ^ 2 / denExp)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_mul, neg_div]
        refine neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hD2.le)
        have hS_eq : (∑ c : Fin (2 ^ (cfg.desc 1).a), qc c * qbar c) = (∑ c, qc c * qIdeal c) / G.K_span ^ 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c _ => by dsimp only [qbar, qbar1]; ring
        rw [hS_eq]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        refine G.hS_ideal_le.trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
        dsimp only [qIdeal, qIdeal1, qHit, qHit1]; rw [← tsum_mul_left]; refine tsum_congr fun u => ?_
        rw [← mul_assoc]; refine congrArg₂ (· * ·) ?_ (tsum_congr fun v => by
          have hadd : (fun j => (G.rep 1 (by decide) (by omega) c j + 2 * u.val j + (G.rep 1 (by decide) (by omega) c j + 2 * v.val j)) / 2) =
              (fun j => (G.rep 1 (by decide) (by omega) c j + 2 * v.val j + (G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / 2) :=
            funext fun j => congrArg (· / 2) (Int.add_comm _ _)
          rw [hadd]; rfl)
        have hqc_ne : qc c ≠ 0 := (hqc_pos c).ne'
        have hZ_ne : G.Z 1 ≠ 0 := (G.hZ_pos 1 (by omega)).ne'
        symm; change qc c * (gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / (G.Z 1 * qc c)) =
          gaussianRho (G.s 1) (G.emb (fun j => G.rep 1 (by decide) (by omega) c j + 2 * u.val j)) / G.Z 1
        field_simp [hqc_ne, hZ_ne]

-- =====================================================================
-- Section 2: Master Single-Trial Theorem (`towerRunModel_good_trial_miss_le`)
-- =====================================================================

/-- Master 1-FIFO single-trial `towerRunModel` miss probability bound. -/
theorem towerRunModel_good_trial_miss_le {B Q : ℕ} (hBQ : B + 5 ≤ Q) :
    Pr{let r ← towerRunModel cfg G.hm1 isShort (TowerArenaState.empty cfg.m) Q}[r.1 ≠ 1] ≤
      Pr{let r ← towerRunModel cfg G.hm1 isShort (TowerArenaState.empty cfg.m) Q}[B < Q - r.2.2.2] +
      ENNReal.ofReal (G.lvl1MissBound + G.uf2Bound + G.babaiBound +
        (towerRunMaxKleinCalls cfg : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) := by
  refine (G.real_towerRun_le_ideal hBQ).trans (add_le_add le_rfl ?_)
  have h1 := G.idealTowerRun_miss_le
  have h3 := G.idealTowerRun_uf2_le
  have h4 := G.idealTowerRun_badStore_le
  have h5 : (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * ENNReal.ofReal ((r.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))) ≤
      ENNReal.ofReal ((towerRunMaxKleinCalls cfg : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) := by
    calc _ ≤ ∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * ENNReal.ofReal ((towerRunMaxKleinCalls cfg : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) := by
          refine tsum_le_tsum fun r => ?_
          by_cases hr : G.idealTowerRun (TowerArenaState.empty cfg.m) r = 0
          · simp only [hr, zero_mul, le_refl]
          · refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))) zero_le
            exact_mod_cast G.idealTowerRun_nCalls_le r hr
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hstep : pmfExp (G.idealTowerRun (TowerArenaState.empty cfg.m))
      (fun r => (if r.hit = false ∨ 0 < r.uf2 ∨ 0 < r.badStore then (1 : ℝ) else 0) +
        (r.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ)) ≤
      (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * (if r.hit = false then (1 : ℝ≥0∞) else 0)) +
      (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * (r.uf2 : ℝ≥0∞)) +
      (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * (r.badStore : ℝ≥0∞)) +
      (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * ENNReal.ofReal ((r.nCalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ))) := by
    unfold pmfExp; simp_rw [← tsum_add]
    refine tsum_le_tsum fun r => ?_
    simp_rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [ENNReal.ofReal_add (by split_ifs <;> [exact zero_le_one; exact le_rfl]) (by positivity)]
    refine add_le_add ?_ le_rfl
    by_cases hh : r.hit = false
    · simp only [hh, true_or, ↓reduceIte, ENNReal.ofReal_one]
      exact (le_self_add (b := (r.uf2 : ℝ≥0∞))).trans (le_self_add (b := (r.badStore : ℝ≥0∞)))
    · by_cases h2' : 0 < r.uf2
      · rw [ite_eq_left (Or.inr (Or.inl h2')), ite_eq_right hh, ENNReal.ofReal_one, zero_add]
        have h12 : (1 : ℝ≥0∞) ≤ (r.uf2 : ℝ≥0∞) := by exact_mod_cast h2'
        exact h12.trans (le_self_add (b := (r.badStore : ℝ≥0∞)))
      · by_cases hb' : 0 < r.badStore
        · rw [ite_eq_left (Or.inr (Or.inr hb')), ite_eq_right hh, ENNReal.ofReal_one, zero_add]
          have h1b : (1 : ℝ≥0∞) ≤ (r.badStore : ℝ≥0∞) := by exact_mod_cast hb'
          exact h1b.trans le_add_self
        · rw [ite_eq_right (by tauto), ENNReal.ofReal_zero]; exact zero_le
  have huf2_nn : 0 ≤ G.uf2Bound := by
    unfold uf2Bound; have hK2 := G.K2_ge1; have hK2p := G.K2_pos; have hLf4 := G.hValid.hLf4
    have ⟨hl0, hl1⟩ := G.lam2_bds
    have hpm1 : G.qMin2 / G.K 2 ≤ 1 := by
      have c0 : Fin (2 ^ (cfg.desc 2).a) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
      exact (div_le_one hK2p).mpr ((G.hq2_cos_ge c0).trans ((G.idealCoset_le_one 2 (by decide) (by omega) c0).trans hK2))
    have hpm0 : 0 < G.qMin2 / G.K 2 := div_pos G.hqMin2_pos hK2p
    have hr0 : 0 ≤ 1 - (1 - G.K 2 ^ 2 / 2) * (G.qMin2 / G.K 2) := by unfold lam2 at hl0 hl1; nlinarith only [hl0, hl1, hpm0, hpm1]
    unfold lam2 at hl0 hl1; positivity
  have hmiss_nn : 0 ≤ G.lvl1MissBound := by unfold lvl1MissBound; exact (Real.exp_pos _).le
  have hbab_nn : 0 ≤ G.babaiBound := by
    have hLf4 := G.hValid.hLf4; unfold babaiBound
    refine add_nonneg (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (G.babaiUnit_nn (l := 3) (by decide)) (mul_nonneg (G.KStore_nn (l := 2) (by decide) (by omega)) (G.hbabai_nn 2 (by decide) (by omega)))))
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (G.babaiUnit_nn (l := 2) (by decide)) (mul_nonneg (G.KStore_nn (l := 1) le_rfl (by omega)) (G.hbabai_nn 1 le_rfl (by omega))))))
      (Finset.sum_nonneg fun j hj => by
        have ⟨hj3, hjL⟩ := Finset.mem_Icc.mp hj
        exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (G.babaiUnit_nn (l := j + 1) (by omega)) (mul_nonneg (G.KStore_nn (l := j) (by omega) hjL) (G.hbabai_nn j (by omega) hjL))))
  refine hstep.trans ((add_le_add (add_le_add (add_le_add h1 h3) h4) h5).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add hmiss_nn huf2_nn,
      ← ENNReal.ofReal_add (add_nonneg hmiss_nn huf2_nn) hbab_nn,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hmiss_nn huf2_nn) hbab_nn) (by positivity)]

end GoodTowerData
end Submission.Tower
