import Submission.Tower.TowerTrialUF2

/-!
# 1-FIFO Babai Store-Failure Bound (`TowerTrialBadStore`)

Proves `idealTowerRun_badStore_le : E[r.badStore] ≤ ENNReal.ofReal G.babaiBound`
under 1-FIFO (Level 3 folded into `hi`, FIFO strictly at Level 2, zero `warm3`!).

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

private theorem badStore_prob_of_pt {l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f)
    {Kval : ℝ} (hK0 : 0 ≤ Kval) {p : PMF (Fin cfg.m → ℤ)}
    (hsupp : ∀ w, p w ≠ 0 → cfg.lvlMem (l + 1) w)
    (hpt : ∀ w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w},
      pmfR p w.val ≤ Kval * (gaussianRho (G.s l) (G.emb w.val) / G.Z l)) :
    (∑' w, p w * (if towerStoreCheck cfg l w then (0 : ℝ≥0∞) else 1)) ≤
      ENNReal.ofReal (Kval * G.babaiTail l) := by
  have hsub : (∑' w, p w * (if towerStoreCheck cfg l w then (0 : ℝ≥0∞) else 1)) =
      ∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w},
        p w.val * (if towerStoreCheck cfg l w.val then (0 : ℝ≥0∞) else 1) :=
    (tsum_subtype_eq_of_zero_outside (cfg.lvlMem (l + 1)) _ fun w hw =>
      hsupp w fun h0 => hw (by rw [h0, zero_mul])).symm
  rw [hsub]
  have hq_nn : ∀ w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w},
      0 ≤ if towerStoreCheck cfg l w.val = false then gaussianRho (G.s l) (G.emb w.val) / G.Z l else 0 :=
    fun w => by
      by_cases h : towerStoreCheck cfg l w.val = false
      · rw [ite_eq_left h]; exact div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos l hlL).le
      · rw [ite_eq_right h]
  have hsum_q : Summable (fun w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w} =>
      if towerStoreCheck cfg l w.val = false then gaussianRho (G.s l) (G.emb w.val) / G.Z l else 0) :=
    ((G.hZ_sum l hlL).summable.div_const _).of_nonneg_of_le hq_nn fun w => by
      by_cases h : towerStoreCheck cfg l w.val = false
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]; exact div_nonneg (gaussianRho_pos _ _).le (G.hZ_pos l hlL).le
  calc (∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w}, p w.val * (if towerStoreCheck cfg l w.val then (0 : ℝ≥0∞) else 1))
      ≤ ∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w},
          ENNReal.ofReal (Kval * (if towerStoreCheck cfg l w.val = false then gaussianRho (G.s l) (G.emb w.val) / G.Z l else 0)) := by
        refine tsum_le_tsum fun w => ?_
        cases hchk : towerStoreCheck cfg l w.val with
        | true => simp only [↓reduceIte, mul_zero, zero_le]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one, ← pmfR_ofReal p w.val]
          exact ENNReal.ofReal_le_ofReal (hpt w)
    _ = ENNReal.ofReal (Kval * ∑' w : {w : Fin cfg.m → ℤ // cfg.lvlMem (l + 1) w},
          if towerStoreCheck cfg l w.val = false then gaussianRho (G.s l) (G.emb w.val) / G.Z l else 0) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun w => mul_nonneg hK0 (hq_nn w)) (hsum_q.mul_left Kval), tsum_mul_left]
    _ ≤ ENNReal.ofReal (Kval * G.babaiTail l) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (G.hbabai_tail l hl1 hlL) hK0)

/-- Telescoping `badStore` step for `idealSupplyOne 2`. -/
private theorem idealSupply2_badStore_cont (S : FullSkel cfg) (hS : G.fullSkelValid S)
    (Φ : TowerArenaState cfg.m → ℝ≥0∞) (B : ℝ≥0∞)
    (hΦ : ∀ S' : FullSkel cfg, G.fullSkelValid S' →
      (∑' ar', fullArenaPMF S' ar' * Φ ar') ≤ B + G.hiBadRem S'.hi 3) :
    (∑' ar, fullArenaPMF S ar * ∑' r, G.idealSupplyOne 2 ar r * ((r.badStore : ℝ≥0∞) + Φ r.ar)) ≤
      B + ENNReal.ofReal (G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2) + G.hiBadRem S.hi 3 := by
  have hLf4 := G.hValid.hLf4
  have h := G.idealSupply2_full_eval 1 S hS Φ B ?_
  · refine (le_of_eq (tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (tsum_congr fun r => by
      simp only [one_mul]))).trans (h.trans (le_of_eq ?_))
    rw [one_mul, G.hiBadUnit_eq_babaiUnit le_rfl (by omega), G.KStore_hi le_rfl,
        ENNReal.ofReal_add (G.babaiUnit_nn (l := 3) (by decide)) (mul_nonneg (by linarith only [G.K2_ge1]) (G.hbabai_nn 2 (by decide) (by omega)))]
    ring
  intro S_hi' hS_hi' p_z hp_z; simp only [one_mul]
  calc (∑ c : Fin (2 ^ (cfg.desc 2).a), ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c.val then pmfR p_z z else 0) * _)
      ≤ ∑ c : Fin (2 ^ (cfg.desc 2).a), ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c.val then pmfR p_z z else 0) * (B + G.hiBadRem S_hi' 3) := by
        refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ zero_le
        have hSv := G.supply2_push_valid S hS S_hi' hS_hi' p_z hp_z c; dsimp only at hSv
        have hhi' : (if (S.qs2 c).length < cfg.fifoCap then
            (⟨S_hi', Function.update S.qs2 c (S.qs2 c ++ [if h : 0 < ∑' z, if towerCoset cfg 2 z = c.val then pmfR p_z z else 0 then condCosetPMF cfg 2 c.val p_z h else G.idealCosetPMF 2 (by decide) (by omega) c]), S.os1⟩ : FullSkel cfg)
          else ⟨S_hi', S.qs2, S.os1⟩).hi = S_hi' := by split_ifs <;> rfl
        have h1 := hΦ _ hSv; rwa [hhi'] at h1
    _ = B + G.hiBadRem S_hi' 3 := by rw [← Finset.sum_mul, sum_coset_pmfR_eq_one G.hValid (l := 2) (by decide) (by omega) p_z, one_mul]

/-- Telescoping `badStore` step for `idealSample 2` (with `KStore 1 = G.alpha` bound on `r.w`). -/
private theorem idealSample2_badStore_cont (S : FullSkel cfg) (hS : G.fullSkelValid S)
    (Φ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞) (B : ℝ≥0∞)
    (hΦ : ∀ (S2 : FullSkel cfg), G.fullSkelValid S2 →
      ∀ (c2 : Fin (2 ^ (cfg.desc 2).a)) (p_W : PMF (Fin cfg.m → ℤ)),
        (∀ w, p_W w ≠ 0 → cfg.lvlMem 2 w) →
        let S_pop : FullSkel cfg := ⟨S2.hi, Function.update S2.qs2 c2 (S2.qs2 c2).tail, S2.os1⟩
        (∑' w, p_W w * ∑' ar', fullArenaPMF S_pop ar' * Φ w ar') ≤ B + G.hiBadRem S2.hi 3) :
    (∑' ar, fullArenaPMF S ar * ∑' r, G.idealSample 2 ar r * ((r.badStore : ℝ≥0∞) + (if towerStoreCheck cfg 1 r.w then (0 : ℝ≥0∞) else 1) + Φ r.w r.ar)) ≤
      B + ENNReal.ofReal (G.babaiUnit 2 + G.KStore 1 * G.babaiTail 1) + G.hiBadRem S.hi 3 := by
  have hLf4 := G.hValid.hLf4
  let badInd : (Fin cfg.m → ℤ) → ℝ≥0∞ := fun w => if towerStoreCheck cfg 1 w then (0 : ℝ≥0∞) else 1
  let contDem : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun z ar =>
    let c := towerCoset cfg 2 z
    if hc : c < 2 ^ (cfg.desc 2).a then
      match ar.fifo 2 c with
      | wOld :: rest => badInd (fun j => (z j + wOld j) / 2) + Φ (fun j => (z j + wOld j) / 2) (ar.setFifo 2 c rest)
      | [] => ∑' wOld, G.idealCosetPMF 2 (by decide) (by omega) ⟨c, hc⟩ wOld *
          (badInd (fun j => (z j + wOld j) / 2) + Φ (fun j => (z j + wOld j) / 2) ar)
    else badInd 0
  let contS2 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar2 => ∑' dem, G.idealSample 3 ar2 dem * ((dem.badStore : ℝ≥0∞) + contDem dem.w dem.ar)
  let contS1 : TowerArenaState cfg.m → ℝ≥0∞ := fun ar1 => ∑' s2, G.idealSupplyOne 2 ar1 s2 * ((s2.badStore : ℝ≥0∞) + contS2 s2.ar)
  have hfold : ∀ ar, (∑' r, G.idealSample 2 ar r * ((r.badStore : ℝ≥0∞) + badInd r.w + Φ r.w r.ar)) =
      ∑' s1, G.idealSupplyOne 2 ar s1 * ((s1.badStore : ℝ≥0∞) + contS1 s1.ar) := fun ar => by
    rw [G.idealSample2_bind_eq ar]; classical
    trans (∑' r : IdealRes cfg.m, ∑' s1 : IdealRes cfg.m, G.idealSupplyOne 2 ar s1 * (((G.idealSupplyOne 2 s1.ar).bind fun s2 => (G.idealSample 3 s2.ar).bind (G.dem2PMF s1 s2)) r * ((r.badStore : ℝ≥0∞) + (badInd r.w + Φ r.w r.ar))))
    · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s1 => by rw [add_assoc, mul_assoc]
    rw [tsum_comm]; refine tsum_congr fun s1 => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 2 ar s1 * ·) ?_
    trans (∑' r : IdealRes cfg.m, ∑' s2 : IdealRes cfg.m, G.idealSupplyOne 2 s1.ar s2 * (((G.idealSample 3 s2.ar).bind (G.dem2PMF s1 s2)) r * ((r.badStore : ℝ≥0∞) + (badInd r.w + Φ r.w r.ar))))
    · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s2 => mul_assoc _ _ _
    rw [tsum_comm]
    have hstep_s2 : ∀ s2 : IdealRes cfg.m,
        (∑' r : IdealRes cfg.m, G.idealSupplyOne 2 s1.ar s2 * (((G.idealSample 3 s2.ar).bind (G.dem2PMF s1 s2)) r * ((r.badStore : ℝ≥0∞) + (badInd r.w + Φ r.w r.ar)))) =
        G.idealSupplyOne 2 s1.ar s2 * (s1.badStore : ℝ≥0∞) + G.idealSupplyOne 2 s1.ar s2 * ((s2.badStore : ℝ≥0∞) + contS2 s2.ar) := fun s2 => by
      rw [ENNReal.tsum_mul_left, ← mul_add]; refine congrArg (G.idealSupplyOne 2 s1.ar s2 * ·) ?_
      trans (∑' r : IdealRes cfg.m, ∑' dem : IdealRes cfg.m, G.idealSample 3 s2.ar dem * (G.dem2PMF s1 s2 dem r * ((r.badStore : ℝ≥0∞) + (badInd r.w + Φ r.w r.ar))))
      · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun dem => mul_assoc _ _ _
      rw [tsum_comm]
      have hstep_d : ∀ dem : IdealRes cfg.m,
          (∑' r : IdealRes cfg.m, G.idealSample 3 s2.ar dem * (G.dem2PMF s1 s2 dem r * ((r.badStore : ℝ≥0∞) + (badInd r.w + Φ r.w r.ar)))) =
          G.idealSample 3 s2.ar dem * ((s1.badStore : ℝ≥0∞) + (s2.badStore : ℝ≥0∞)) + G.idealSample 3 s2.ar dem * ((dem.badStore : ℝ≥0∞) + contDem dem.w dem.ar) := fun dem => by
        rw [ENNReal.tsum_mul_left, ← mul_add]; refine congrArg (G.idealSample 3 s2.ar dem * ·) ?_
        have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) dem.w
        dsimp only [dem2PMF, contDem]
        cases hq : dem.ar.fifo 2 (towerCoset cfg 2 dem.w) with
        | cons wOld rest =>
          rw [dite_eq_left hc_lt, tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul]
          dsimp only; rw [Nat.cast_add, Nat.cast_add, dite_eq_left hc_lt]; ring
        | nil =>
          rw [dite_eq_left hc_lt, dite_eq_left hc_lt]
          let mkR2 : (Fin cfg.m → ℤ) → IdealRes cfg.m := fun wOld =>
            ⟨fun j => (dem.w j + wOld j) / 2, dem.ar, s1.uf2 + s2.uf2 + dem.uf2 + 1,
             s1.badStore + s2.badStore + dem.badStore, s1.nCalls + s2.nCalls + dem.nCalls⟩
          trans (∑' r : IdealRes cfg.m, ∑' wOld : Fin cfg.m → ℤ, (if r = mkR2 wOld then G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld else 0) * ((r.badStore : ℝ≥0∞) + (badInd r.w + Φ r.w r.ar)))
          · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          have hin : ∀ wOld : Fin cfg.m → ℤ,
              (∑' r : IdealRes cfg.m, (if r = mkR2 wOld then G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld else 0) * ((r.badStore : ℝ≥0∞) + (badInd r.w + Φ r.w r.ar))) =
              G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld * ((s1.badStore : ℝ≥0∞) + (s2.badStore : ℝ≥0∞) + (dem.badStore : ℝ≥0∞)) +
              G.idealCosetPMF 2 (by decide) (by omega) ⟨towerCoset cfg 2 dem.w, hc_lt⟩ wOld * (badInd (fun j => (dem.w j + wOld j) / 2) + Φ (fun j => (dem.w j + wOld j) / 2) dem.ar) := fun wOld => by
            rw [tsum_eq_single (mkR2 wOld) (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]
            dsimp only [mkR2]; rw [Nat.cast_add, Nat.cast_add, mul_add]
          rw [tsum_congr hin, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; ring
      rw [tsum_congr hstep_d, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; ring
    rw [tsum_congr hstep_s2, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hfold ar)]
  have hdem : ∀ S2 : FullSkel cfg, G.fullSkelValid S2 →
      (∑' ar2, fullArenaPMF S2 ar2 * contS2 ar2) ≤
        B + ENNReal.ofReal (G.babaiUnit 3 + G.KStore 1 * G.babaiTail 1) + G.hiBadRem S2.hi 3 := fun S2 hS2 => by
    have hK1_eq : G.KStore 1 = G.alpha := G.KStore_1
    have h := G.idealSample3_full_eval 1 S2 hS2 contDem (B + ENNReal.ofReal (G.KStore 1 * G.babaiTail 1)) ?_
    · refine (le_of_eq (tsum_congr fun ar2 => congrArg (fullArenaPMF S2 ar2 * ·) (tsum_congr fun dem => by
        simp only [one_mul]))).trans (h.trans (le_of_eq ?_))
      rw [one_mul, G.hiBadUnit_eq_babaiUnit le_rfl (by omega),
          ENNReal.ofReal_add (G.babaiUnit_nn (l := 3) (by decide)) (mul_nonneg (G.KStore_nn (l := 1) le_rfl (by omega)) (G.hbabai_nn 1 le_rfl (by omega)))]
      ring
    intro S_hi' hS_hi' p_Z hpZ; simp only [one_mul]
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
    obtain ⟨hpW_supp, halpha_hi, _⟩ := G.fifo2_uncond_bounds hpZ p_s2 hps2
    have hpart : (∑' z, p_Z z * ∑' ar', fullArenaPMF S2' ar' * contDem z ar') =
        ∑ c2 : Fin (2 ^ (cfg.desc 2).a), ∑' z, (if towerCoset cfg 2 z = c2.val then p_Z z else 0) * ∑' ar', fullArenaPMF S2' ar' * contDem z ar' := by
      rw [← ennreal_tsum_sum]; refine tsum_congr fun z => ?_
      have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z
      rw [Finset.sum_eq_single ⟨towerCoset cfg 2 z, hc_lt⟩
        (fun c2 _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm)), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    have hpart_bad : (∑' z, p_Z z * ∑' wOld, p_s2 ⟨towerCoset cfg 2 z, towerCoset_lt G.hValid (by decide) (by omega) z⟩ wOld * badInd (fun j => (z j + wOld j) / 2)) =
        ∑ c2 : Fin (2 ^ (cfg.desc 2).a), ∑' z, (if towerCoset cfg 2 z = c2.val then p_Z z else 0) * ∑' wOld, p_s2 c2 wOld * badInd (fun j => (z j + wOld j) / 2) := by
      rw [← ennreal_tsum_sum]; refine tsum_congr fun z => ?_
      have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 2) (by omega) z
      rw [Finset.sum_eq_single ⟨towerCoset cfg 2 z, hc_lt⟩
        (fun c2 _ hne => by rw [ite_eq_right (fun h => hne (Fin.ext h.symm)), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    rw [hpart]
    calc (∑ c2 : Fin (2 ^ (cfg.desc 2).a), _)
        ≤ (∑ c2 : Fin (2 ^ (cfg.desc 2).a), ∑' z, (if towerCoset cfg 2 z = c2.val then p_Z z else 0) * ∑' wOld, p_s2 c2 wOld * badInd (fun j => (z j + wOld j) / 2)) +
          (∑ c2 : Fin (2 ^ (cfg.desc 2).a), ENNReal.ofReal (∑' z, if towerCoset cfg 2 z = c2.val then pmfR p_Z z else 0) * (B + G.hiBadRem S_hi' 3)) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun c2 _ => ?_
          obtain ⟨hZp2, hcond2⟩ := G.condCoset_isGood (by decide) (by omega) hpZ c2
          rw [tsum_condCoset_eq cfg 2 c2.val p_Z hZp2, tsum_condCoset_eq cfg 2 c2.val p_Z hZp2, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          let pc2 := condCosetPMF cfg 2 c2.val p_Z hZp2
          let S_pop2 : FullSkel cfg := ⟨S2'.hi, Function.update S2'.qs2 c2 (S2'.qs2 c2).tail, S2'.os1⟩
          have hbody : ∀ z, pc2 z * ∑' ar', fullArenaPMF S2' ar' * contDem z ar' =
              pc2 z * ∑' wOld, p_s2 c2 wOld * badInd (fun j => (z j + wOld j) / 2) +
              pc2 z * ∑' wOld, p_s2 c2 wOld * ∑' ar', fullArenaPMF S_pop2 ar' * Φ (fun j => (z j + wOld j) / 2) ar' := fun z => by
            by_cases hz : pc2 z = 0; · simp only [hz, zero_mul, add_zero]
            have hzc := (hcond2.1 z hz).2
            rw [← mul_add]; refine congrArg (pc2 z * ·) ?_
            have hrew_z : (∑' ar', fullArenaPMF S2' ar' * contDem z ar') =
                ∑' ar', fullArenaPMF S2' ar' * (match ar'.fifo 2 c2.val with
                  | wOld :: rest => badInd (fun j => (z j + wOld j) / 2) + Φ (fun j => (z j + wOld j) / 2) (ar'.setFifo 2 c2.val rest)
                  | [] => ∑' wOld, G.idealCosetPMF 2 (by decide) (by omega) c2 wOld *
                      (badInd (fun j => (z j + wOld j) / 2) + Φ (fun j => (z j + wOld j) / 2) ar')) :=
              tsum_congr fun ar' => by dsimp only [contDem]; rw [hzc, dite_eq_left c2.isLt]
            have hpop := G.pop2_eval_eq S2' c2 (fun wOld ar' => badInd (fun j => (z j + wOld j) / 2) + Φ (fun j => (z j + wOld j) / 2) ar')
            dsimp only at hpop
            refine hrew_z.trans (hpop.trans ?_)
            have hsp : ∀ wOld, p_s2 c2 wOld * ∑' ar', fullArenaPMF S_pop2 ar' * (badInd (fun j => (z j + wOld j) / 2) + Φ (fun j => (z j + wOld j) / 2) ar') =
                p_s2 c2 wOld * badInd (fun j => (z j + wOld j) / 2) + p_s2 c2 wOld * ∑' ar', fullArenaPMF S_pop2 ar' * Φ (fun j => (z j + wOld j) / 2) ar' := fun wOld => by
              rw [tsum_congr fun ar' => mul_add _ _ _, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, mul_add]
            exact (tsum_congr hsp).trans tsum_add
          rw [tsum_congr hbody, tsum_add]; refine add_le_add le_rfl ?_
          have hcomb_eq : (∑' z, pc2 z * ∑' wOld, p_s2 c2 wOld * ∑' ar', fullArenaPMF S_pop2 ar' * Φ (fun j => (z j + wOld j) / 2) ar') =
              ∑' w, combPMF pc2 (p_s2 c2) w * ∑' ar', fullArenaPMF S_pop2 ar' * Φ w ar' := by
            let gΦ := fun w => ∑' ar', fullArenaPMF S_pop2 ar' * Φ w ar'
            symm; unfold combPMF; classical
            trans (∑' w, ∑' z, pc2 z * ((∑' wOld, if w = fun j => (z j + wOld j) / 2 then p_s2 c2 wOld else 0) * gΦ w))
            · exact tsum_congr fun w => by
                rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
                exact tsum_congr fun z => by
                  rw [mul_assoc]; refine congrArg (pc2 z * ·) (congrArg (· * gΦ w) (by rw [PMF.map_apply]; exact tsum_congr fun _ => by convert rfl))
            rw [tsum_comm]; refine tsum_congr fun z => ?_
            trans (∑' w, ∑' wOld, pc2 z * ((if w = fun j => (z j + wOld j) / 2 then p_s2 c2 wOld else 0) * gΦ w))
            · exact tsum_congr fun w => by rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
            rw [tsum_comm, ← ENNReal.tsum_mul_left]; refine tsum_congr fun wOld => ?_
            rw [tsum_eq_single (fun j => (z j + wOld j) / 2) (fun w hw => by rw [ite_eq_right hw, zero_mul, mul_zero]), ite_eq_left rfl]
          rw [hcomb_eq]
          have hpW_c_supp : ∀ w, combPMF pc2 (p_s2 c2) w ≠ 0 → cfg.lvlMem 2 w := fun w hw => by
            unfold combPMF at hw; rw [← PMF.mem_support_iff, PMF.mem_support_bind_iff] at hw
            rcases hw with ⟨z, hz, hw⟩; rw [PMF.mem_support_map_iff] at hw; rcases hw with ⟨wOld, hwOld, rfl⟩
            have hzm := hcond2.1 z ((PMF.mem_support_iff _ _).mp hz)
            have hom := (hps2 c2).1 wOld ((PMF.mem_support_iff _ _).mp hwOld)
            exact G.comb_lvlMem (by decide : 1 ≤ 2) (by omega) c2 hzm.1 hom.1 hzm.2 hom.2
          exact hΦ S2' hS2' c2 (combPMF pc2 (p_s2 c2)) hpW_c_supp
      _ = (∑' w, p_W w * badInd w) + (B + G.hiBadRem S_hi' 3) := by
          rw [← hpart_bad, G.recomb_c2 p_Z p_s2 badInd, ← Finset.sum_mul, sum_coset_pmfR_eq_one G.hValid (l := 2) (by decide) (by omega) p_Z, one_mul]
      _ ≤ ENNReal.ofReal (G.KStore 1 * G.babaiTail 1) + (B + G.hiBadRem S_hi' 3) :=
          add_le_add (G.badStore_prob_of_pt (l := 1) le_rfl (by omega) (G.KStore_nn (l := 1) le_rfl (by omega)) hpW_supp
            fun w => by rw [hK1_eq]; exact halpha_hi w) le_rfl
      _ = B + ENNReal.ofReal (G.KStore 1 * G.babaiTail 1) + G.hiBadRem S_hi' 3 := by ring
  have h1 : ∀ S1 : FullSkel cfg, G.fullSkelValid S1 →
      (∑' ar1, fullArenaPMF S1 ar1 * contS1 ar1) ≤
        B + ENNReal.ofReal (G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2) +
        ENNReal.ofReal (G.babaiUnit 3 + G.KStore 1 * G.babaiTail 1) + G.hiBadRem S1.hi 3 := fun S1 hS1 => by
    have h := G.idealSupply2_badStore_cont S1 hS1 contS2 (B + ENNReal.ofReal (G.babaiUnit 3 + G.KStore 1 * G.babaiTail 1))
      fun S' hS' => hdem S' hS'
    calc _ ≤ _ := h
      _ = _ := by ring
  have h0 := G.idealSupply2_badStore_cont S hS contS1
    (B + ENNReal.ofReal (G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2) + ENNReal.ofReal (G.babaiUnit 3 + G.KStore 1 * G.babaiTail 1))
    fun S' hS' => h1 S' hS'
  refine h0.trans (le_of_eq ?_)
  have hb3 := G.babaiUnit_nn (l := 3) (by decide)
  have hk2 := mul_nonneg (G.KStore_nn (l := 2) (by decide) (by omega)) (G.hbabai_nn 2 (by decide) (by omega))
  have hk1 := mul_nonneg (G.KStore_nn (l := 1) le_rfl (by omega)) (G.hbabai_nn 1 le_rfl (by omega))
  have h2_eq := G.babaiUnit_low 2 (by decide) (by decide)
  have hsum2 : ENNReal.ofReal (G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2) +
        ENNReal.ofReal (G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2) +
        ENNReal.ofReal (G.babaiUnit 3 + G.KStore 1 * G.babaiTail 1) =
      ENNReal.ofReal (G.babaiUnit 2 + G.KStore 1 * G.babaiTail 1) := by
    rw [← ENNReal.ofReal_add (add_nonneg hb3 hk2) (add_nonneg hb3 hk2),
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hb3 hk2) (add_nonneg hb3 hk2)) (add_nonneg hb3 hk1)]
    congr 1; linarith only [h2_eq]
  rw [show B + ENNReal.ofReal (G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2) +
          ENNReal.ofReal (G.babaiUnit 3 + G.KStore 1 * G.babaiTail 1) +
          ENNReal.ofReal (G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2) + G.hiBadRem S.hi 3 =
        B + (ENNReal.ofReal (G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2) +
          ENNReal.ofReal (G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2) +
          ENNReal.ofReal (G.babaiUnit 3 + G.KStore 1 * G.babaiTail 1)) + G.hiBadRem S.hi 3 by ring, hsum2]

/-- Master 1-FIFO Babai store-failure bound: `E[r.badStore] ≤ ENNReal.ofReal G.babaiBound`. -/
theorem idealTowerRun_badStore_le :
    (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * (r.badStore : ℝ≥0∞)) ≤
      ENNReal.ofReal G.babaiBound := by
  have hLf4 := G.hValid.hLf4
  -- Step A: `idealLvl1Loop n`
  have hl1 : ∀ n (S : FullSkel cfg), G.fullSkelValid S →
      (∑' ar, fullArenaPMF S ar * ∑' r, G.idealLvl1Loop n ar r * (r.badStore : ℝ≥0∞)) ≤
        (n : ℝ≥0∞) * ENNReal.ofReal (G.babaiUnit 2 + G.KStore 1 * G.babaiTail 1) + G.hiBadRem S.hi 3 := by
    intro n; induction n with
    | zero =>
      intro S _
      have hrew : ∀ ar, (∑' r, G.idealLvl1Loop 0 ar r * (r.badStore : ℝ≥0∞)) = 0 := fun ar => by
        unfold idealLvl1Loop; rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul]; simp only [Nat.cast_zero]
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hrew ar)]
      simp only [mul_zero, tsum_zero, zero_le]
    | succ n ih =>
      intro S hS
      let Φ : (Fin cfg.m → ℤ) → TowerArenaState cfg.m → ℝ≥0∞ := fun w ar1 =>
        let c := towerCoset cfg 1 w
        match ar1.oneSlot 1 c with
        | none => ∑' r2, G.idealLvl1Loop n (ar1.setOneSlot 1 c (some w)) r2 * (r2.badStore : ℝ≥0∞)
        | some wOld =>
          if isShort (fun j => (w j + wOld j) / 2) then 0
          else ∑' r2, G.idealLvl1Loop n (ar1.setOneSlot 1 c none) r2 * (r2.badStore : ℝ≥0∞)
      have hfold : ∀ ar, (∑' r, G.idealLvl1Loop (n + 1) ar r * (r.badStore : ℝ≥0∞)) ≤
          ∑' r1, G.idealSample 2 ar r1 * ((r1.badStore : ℝ≥0∞) + (if towerStoreCheck cfg 1 r1.w then (0 : ℝ≥0∞) else 1) + Φ r1.w r1.ar) := fun ar => by
        unfold idealLvl1Loop; classical
        trans (∑' r, ∑' r1, G.idealSample 2 ar r1 * ((match r1.ar.oneSlot 1 (towerCoset cfg 1 r1.w) with
          | none => (G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w))).map fun (r2 : IdealRunRes cfg.m) =>
              (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2,
                r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
          | some wOld => if isShort (fun j => (r1.w j + wOld j) / 2) then
              PMF.pure (⟨true, r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none, r1.uf2, r1.badStore, r1.nCalls⟩ : IdealRunRes cfg.m)
            else (G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none)).map fun (r2 : IdealRunRes cfg.m) =>
              (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)) r * (r.badStore : ℝ≥0∞)))
        · exact le_of_eq (tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun r1 => mul_assoc _ _ _)
        rw [tsum_comm]; refine tsum_le_tsum fun r1 => ?_; rw [ENNReal.tsum_mul_left]; refine mul_le_mul_of_nonneg_left ?_ zero_le
        dsimp only [Φ]; cases hos : r1.ar.oneSlot 1 (towerCoset cfg 1 r1.w) with
        | none =>
          refine le_of_eq ?_
          trans (∑' r, ∑' r2, (if r = (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m) then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 else 0) * (r.badStore : ℝ≥0∞))
          · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          have hmap_in : ∀ r2 : IdealRunRes cfg.m,
              (∑' r : IdealRunRes cfg.m, (if r = (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
                then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 else 0) * (r.badStore : ℝ≥0∞)) =
              G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 * ((r1.badStore : ℝ≥0∞) + (if towerStoreCheck cfg 1 r1.w then (0 : ℝ≥0∞) else 1)) +
              G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) (some r1.w)) r2 * (r2.badStore : ℝ≥0∞) := fun r2 => by
            rw [tsum_eq_single (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + (if towerStoreCheck cfg 1 r1.w then 0 else 1) + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
              (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]; dsimp only
            rw [Nat.cast_add, Nat.cast_add, mul_add]
            cases hchk : towerStoreCheck cfg 1 r1.w <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.cast_zero, Nat.cast_one]
          rw [tsum_congr hmap_in, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        | some wOld =>
          by_cases hsh : isShort (fun j => (r1.w j + wOld j) / 2) = true
          · simp only [hsh, ↓reduceIte]; rw [tsum_eq_single _ (fun r hr => by rw [PMF.pure_apply_of_ne _ _ hr, zero_mul]), PMF.pure_apply_self, one_mul, add_zero]
            exact le_self_add
          · simp only [hsh, Bool.false_eq_true, ↓reduceIte]
            trans (∑' r, ∑' r2, (if r = (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m) then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 else 0) * (r.badStore : ℝ≥0∞))
            · exact le_of_eq (tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right])
            rw [tsum_comm]
            have hmap_in : ∀ r2 : IdealRunRes cfg.m,
                (∑' r : IdealRunRes cfg.m, (if r = (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
                  then G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 else 0) * (r.badStore : ℝ≥0∞)) =
                G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 * (r1.badStore : ℝ≥0∞) +
                G.idealLvl1Loop n (r1.ar.setOneSlot 1 (towerCoset cfg 1 r1.w) none) r2 * (r2.badStore : ℝ≥0∞) := fun r2 => by
              rw [tsum_eq_single (⟨r2.hit, r2.ar, r1.uf2 + r2.uf2, r1.badStore + r2.badStore, r1.nCalls + r2.nCalls⟩ : IdealRunRes cfg.m)
                (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]; dsimp only; rw [Nat.cast_add, mul_add]
            rw [tsum_congr hmap_in, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            exact add_le_add le_self_add le_rfl
      refine (tsum_le_tsum fun ar => mul_le_mul_of_nonneg_left (hfold ar) zero_le).trans ?_
      have h := G.idealSample2_badStore_cont S hS Φ ((n : ℝ≥0∞) * ENNReal.ofReal (G.babaiUnit 2 + G.KStore 1 * G.babaiTail 1))
        fun S2 hS2 c2 p_W hpW_supp => by
          let S_pop : FullSkel cfg := ⟨S2.hi, Function.update S2.qs2 c2 (S2.qs2 c2).tail, S2.os1⟩
          have hSp := G.pop2_valid S2 hS2 S2.hi hS2.1 c2
          calc (∑' w, p_W w * ∑' ar', fullArenaPMF S_pop ar' * Φ w ar')
              ≤ ∑' w, p_W w * ((n : ℝ≥0∞) * ENNReal.ofReal (G.babaiUnit 2 + G.KStore 1 * G.babaiTail 1) + G.hiBadRem S2.hi 3) := by
                refine tsum_le_tsum fun w => ?_
                by_cases hw : p_W w = 0; · simp only [hw, zero_mul, le_refl]
                refine mul_le_mul_of_nonneg_left ?_ zero_le
                have hwm := hpW_supp w hw
                have hc_lt := towerCoset_lt G.hValid (by decide : 1 ≤ 1) (by omega) w
                have hstep_os1 : ∀ v : Option (Fin cfg.m → ℤ),
                    (∀ u, v = some u → cfg.lvlMem 2 u ∧ towerCoset cfg 1 u = towerCoset cfg 1 w) →
                    (∑' ar', fullArenaPMF S_pop ar' * ∑' r2, G.idealLvl1Loop n (ar'.setOneSlot 1 (towerCoset cfg 1 w) v) r2 * (r2.badStore : ℝ≥0∞)) ≤
                      (n : ℝ≥0∞) * ENNReal.ofReal (G.babaiUnit 2 + G.KStore 1 * G.babaiTail 1) + G.hiBadRem S2.hi 3 := fun v hv => by
                  let Sv : FullSkel cfg := ⟨S_pop.hi, S_pop.qs2, fun c' => if c' = towerCoset cfg 1 w then v else S_pop.os1 c'⟩
                  have hSv : G.fullSkelValid Sv :=
                    ⟨hSp.1, hSp.2.1, fun c' u hu => by
                      dsimp only [Sv] at hu; by_cases hc : c' = towerCoset cfg 1 w
                      · rw [ite_eq_left hc] at hu; exact ⟨hc.symm ▸ hc_lt, (hv u hu).1, hc.symm ▸ (hv u hu).2⟩
                      · rw [ite_eq_right hc] at hu; exact hSp.2.2 c' u hu⟩
                  have hmap_ar : (∑' a, fullArenaPMF S_pop a * ∑' r2, G.idealLvl1Loop n (a.setOneSlot 1 (towerCoset cfg 1 w) v) r2 * (r2.badStore : ℝ≥0∞)) =
                      ∑' ar', fullArenaPMF Sv ar' * ∑' r2, G.idealLvl1Loop n ar' r2 * (r2.badStore : ℝ≥0∞) := by
                    dsimp only [Sv]; rw [← fullArenaPMF_setOneSlot1 S_pop (towerCoset cfg 1 w) v]; symm; classical
                    let gL := fun ar' => ∑' r2, G.idealLvl1Loop n ar' r2 * (r2.badStore : ℝ≥0∞)
                    trans (∑' ar', ∑' a, fullArenaPMF S_pop a * ((if ar' = a.setOneSlot 1 (towerCoset cfg 1 w) v then (1 : ℝ≥0∞) else 0) * gL ar'))
                    · exact tsum_congr fun ar' => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]; refine tsum_congr fun a => by by_cases he : ar' = a.setOneSlot 1 (towerCoset cfg 1 w) v <;> simp only [he, ↓reduceIte, one_mul, zero_mul, mul_zero, gL]
                    rw [tsum_comm]; exact tsum_congr fun a => by rw [tsum_eq_single (a.setOneSlot 1 (towerCoset cfg 1 w) v) (fun ar' hne => by rw [ite_eq_right hne, zero_mul, mul_zero]), ite_eq_left rfl, one_mul]
                  rw [hmap_ar]; exact ih Sv hSv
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
            _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      refine h.trans (le_of_eq ?_); push_cast; ring
  -- Step B: `idealWarmup 2 t`
  set N : ℕ := cfg.n1Outer * cfg.n1Inner
  let Φ_l1 := fun ar1 => ∑' r1, G.idealLvl1Loop N ar1 r1 * (r1.badStore : ℝ≥0∞)
  have hw2 : ∀ (t : ℕ) (S : FullSkel cfg), G.fullSkelValid S →
      (∑' ar, fullArenaPMF S ar * ∑' w2, G.idealWarmup 2 t ar w2 * ((w2.badStore : ℝ≥0∞) + Φ_l1 w2.ar)) ≤
        (t : ℝ≥0∞) * ENNReal.ofReal (G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2) +
        (N : ℝ≥0∞) * ENNReal.ofReal (G.babaiUnit 2 + G.KStore 1 * G.babaiTail 1) + G.hiBadRem S.hi 3 := by
    intro t; induction t with
    | zero =>
      intro S hS; unfold idealWarmup
      have hrew : ∀ ar, (∑' w2, PMF.pure (⟨0, ar, 0, 0, 0⟩ : IdealRes cfg.m) w2 * ((w2.badStore : ℝ≥0∞) + Φ_l1 w2.ar)) = Φ_l1 ar := fun ar => by
        rw [tsum_eq_single _ (fun w2 hw => by rw [PMF.pure_apply_of_ne _ _ hw, zero_mul]), PMF.pure_apply_self, one_mul]; simp only [Nat.cast_zero, zero_add]
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hrew ar)]
      simp only [Nat.cast_zero, zero_mul, zero_add]; exact hl1 N S hS
    | succ t ih =>
      intro S hS
      let Ψ_t := fun ar1 => ∑' w2, G.idealWarmup 2 t ar1 w2 * ((w2.badStore : ℝ≥0∞) + Φ_l1 w2.ar)
      have hfold_w : ∀ ar, (∑' w2, G.idealWarmup 2 (t + 1) ar w2 * ((w2.badStore : ℝ≥0∞) + Φ_l1 w2.ar)) =
          ∑' s, G.idealSupplyOne 2 ar s * ((s.badStore : ℝ≥0∞) + Ψ_t s.ar) := fun ar => by
        unfold idealWarmup; classical
        trans (∑' w2 : IdealRes cfg.m, ∑' s : IdealRes cfg.m, G.idealSupplyOne 2 ar s *
          (((G.idealWarmup 2 t s.ar).map fun r2 => (⟨r2.w, r2.ar, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ : IdealRes cfg.m)) w2 * ((w2.badStore : ℝ≥0∞) + Φ_l1 w2.ar)))
        · exact tsum_congr fun w2 => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun s => mul_assoc _ _ _
        rw [tsum_comm]; refine tsum_congr fun s => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealSupplyOne 2 ar s * ·) ?_
        trans (∑' w2 : IdealRes cfg.m, ∑' r2 : IdealRes cfg.m, (if w2 = (⟨r2.w, r2.ar, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ : IdealRes cfg.m) then G.idealWarmup 2 t s.ar r2 else 0) * ((w2.badStore : ℝ≥0∞) + Φ_l1 w2.ar))
        · exact tsum_congr fun w2 => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
        rw [tsum_comm]
        have hin : ∀ r2 : IdealRes cfg.m,
            (∑' w2 : IdealRes cfg.m, (if w2 = (⟨r2.w, r2.ar, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ : IdealRes cfg.m) then G.idealWarmup 2 t s.ar r2 else 0) * ((w2.badStore : ℝ≥0∞) + Φ_l1 w2.ar)) =
            G.idealWarmup 2 t s.ar r2 * (s.badStore : ℝ≥0∞) + G.idealWarmup 2 t s.ar r2 * ((r2.badStore : ℝ≥0∞) + Φ_l1 r2.ar) := fun r2 => by
          rw [tsum_eq_single (⟨r2.w, r2.ar, s.uf2 + r2.uf2, s.badStore + r2.badStore, s.nCalls + r2.nCalls⟩ : IdealRes cfg.m)
            (fun w2 hw => by rw [ite_eq_right hw, zero_mul]), ite_eq_left rfl]; dsimp only; rw [Nat.cast_add]; ring
        rw [tsum_congr hin, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [tsum_congr fun ar => congrArg (fullArenaPMF S ar * ·) (hfold_w ar)]
      have h := G.idealSupply2_badStore_cont S hS Ψ_t
        ((t : ℝ≥0∞) * ENNReal.ofReal (G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2) +
         (N : ℝ≥0∞) * ENNReal.ofReal (G.babaiUnit 2 + G.KStore 1 * G.babaiTail 1)) ih
      refine h.trans (le_of_eq ?_); push_cast; ring
  -- Combine at `G.fullSkelEmpty`
  have hrun_eq : (∑' r, G.idealTowerRun (TowerArenaState.empty cfg.m) r * (r.badStore : ℝ≥0∞)) =
      ∑' ar, fullArenaPMF G.fullSkelEmpty ar * ∑' w2, G.idealWarmup 2 cfg.warm2 ar w2 * ((w2.badStore : ℝ≥0∞) + Φ_l1 w2.ar) := by
    rw [G.fullArenaPMF_empty, tsum_eq_single (TowerArenaState.empty cfg.m) (fun ar har => by rw [PMF.pure_apply_of_ne _ _ har, zero_mul]), PMF.pure_apply_self, one_mul]
    unfold idealTowerRun; classical
    trans (∑' r : IdealRunRes cfg.m, ∑' w2 : IdealRes cfg.m, G.idealWarmup 2 cfg.warm2 (TowerArenaState.empty cfg.m) w2 *
      (((G.idealLvl1Loop N w2.ar).map fun r1 =>
        (⟨r1.hit, r1.ar, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m)) r * (r.badStore : ℝ≥0∞)))
    · exact tsum_congr fun r => by rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]; exact tsum_congr fun w2 => mul_assoc _ _ _
    rw [tsum_comm]; refine tsum_congr fun w2 => ?_; rw [ENNReal.tsum_mul_left]; refine congrArg (G.idealWarmup 2 cfg.warm2 _ w2 * ·) ?_
    trans (∑' r : IdealRunRes cfg.m, ∑' r1 : IdealRunRes cfg.m, (if r = (⟨r1.hit, r1.ar, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m) then G.idealLvl1Loop N w2.ar r1 else 0) * (r.badStore : ℝ≥0∞))
    · exact tsum_congr fun r => by rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    have hin : ∀ r1 : IdealRunRes cfg.m,
        (∑' r : IdealRunRes cfg.m, (if r = (⟨r1.hit, r1.ar, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m) then G.idealLvl1Loop N w2.ar r1 else 0) * (r.badStore : ℝ≥0∞)) =
        G.idealLvl1Loop N w2.ar r1 * (w2.badStore : ℝ≥0∞) + G.idealLvl1Loop N w2.ar r1 * (r1.badStore : ℝ≥0∞) := fun r1 => by
      rw [tsum_eq_single (⟨r1.hit, r1.ar, w2.uf2 + r1.uf2, w2.badStore + r1.badStore, w2.nCalls + r1.nCalls⟩ : IdealRunRes cfg.m)
        (fun r hr => by rw [ite_eq_right hr, zero_mul]), ite_eq_left rfl]; dsimp only; rw [Nat.cast_add, mul_add]
    rw [tsum_congr hin, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hrun_eq]
  refine (hw2 cfg.warm2 G.fullSkelEmpty G.fullSkelEmpty_valid).trans (le_of_eq ?_)
  rw [G.hiBadRem_empty_3]; unfold babaiBound; dsimp only [N]
  have hnn3 : 0 ≤ G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2 :=
    add_nonneg (G.babaiUnit_nn (l := 3) (by decide)) (mul_nonneg (G.KStore_nn (l := 2) (by decide) (by omega)) (G.hbabai_nn 2 (by decide) (by omega)))
  have hnn2 : 0 ≤ G.babaiUnit 2 + G.KStore 1 * G.babaiTail 1 :=
    add_nonneg (G.babaiUnit_nn (l := 2) (by decide)) (mul_nonneg (G.KStore_nn (l := 1) le_rfl (by omega)) (G.hbabai_nn 1 le_rfl (by omega)))
  have hnnS : 0 ≤ ∑ j ∈ Finset.Icc 3 cfg.L_f, ((2 ^ (cfg.desc j).a : ℕ) : ℝ) * (G.babaiUnit (j + 1) + G.KStore j * G.babaiTail j) :=
    Finset.sum_nonneg fun j hj => by
      have ⟨hj3, hjL⟩ := Finset.mem_Icc.mp hj
      exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (G.babaiUnit_nn (l := j + 1) (by omega)) (mul_nonneg (G.KStore_nn (l := j) (by omega) hjL) (G.hbabai_nn j (by omega) hjL)))
  rw [← ENNReal.ofReal_natCast cfg.warm2, ← ENNReal.ofReal_natCast (cfg.n1Outer * cfg.n1Inner),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hnn3) (mul_nonneg (Nat.cast_nonneg _) hnn2),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hnn3) (mul_nonneg (Nat.cast_nonneg _) hnn2)) hnnS]

end GoodTowerData
end Submission.Tower
