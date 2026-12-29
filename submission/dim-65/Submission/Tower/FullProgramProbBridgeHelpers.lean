import Submission.Tower.FullProgramProbBridgeGeom

/-!
# Helper Lemmas for Good-Trial Construction & Single-Trial Miss Bound (`FullProgramProbBridgeHelpers`)

Contains the self-contained building blocks used by `FullProgramProbBridge.lean`:
1. Top-level kernel-decided table facts (`dimParams_prime_ranges`, `opt5CN1Total_pos_all`,
   `scaleAN1_le_max_all`, `lightN1_le_max_all`, `levelDesc12_facts_all`).
2. `prEvent_map_eq`, `prEvent_bind_pure_eq`, and `prEvent_cond_good_le` (measure-theoretic
   conditioning combinator matching `PrimeTrialSpec.hpm_bound`).
3. `evalTower1FifoNatParam_cert_bounds` (unpacking `cert.ok = true`).
4. `towerLvlMem_shifted_smoothing`, `gaussianRho_shift_two_mul`, and `towerLvlMem_babai_tail_le`.
5. `towerKRec` downward distortion recursion and `goodTowerData_miss_le_core` (opaque `GoodTowerData`
   numeric assembly).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators ENNReal Matrix
open OracleComp MeasureTheory ProbabilityTheory SampleableType Real
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open Submission.Common Submission.Babai Submission.Klein
open Submission.Math.ProthPrimes Submission.Math.SuperlatticeStep1
open Submission.Math.FlagHom (InvMod2Matrix cycleSublattice dualSubspace)
open Submission.Math.GaussianPoisson
open Submission.Math.TowerDistortion Submission.Math.ChebyshevCap

-- =====================================================================
-- Section 0: Fast Top-Level Kernel-Decided Table Facts (`40 ≤ m ≤ 65`)
-- =====================================================================

theorem dimParams_prime_ranges :
    ∀ idx : Fin 26,
      let dp := dimParams (40 + idx.val)
      dp.nLightPrimes = 18 ∧ 18 ≤ dp.jMax ∧ dp.jMax ≤ 144 ∧ dp.nScaleAPrimes ≤ 18 := by
  decide

theorem opt5CN1Total_pos_all :
    ∀ idx : Fin 26, ∀ isH isA : Bool, ∀ j : Fin 18,
      (isA = true → (dimParams (40 + idx.val)).isTwoScale = true ∧ 7 ≤ j.val ∧
        j.val < (dimParams (40 + idx.val)).nScaleAPrimes) →
      1 ≤ opt5CN1Total (40 + idx.val) isH isA j.val := by
  decide

theorem opt5CN1Total_le_max_all :
    ∀ idx : Fin 26, ∀ isH isA : Bool, ∀ j : Fin 18,
      (isA = true → (dimParams (40 + idx.val)).isTwoScale = true) →
      opt5CN1Total (40 + idx.val) isH isA j.val ≤ opt5CMaxN1 (40 + idx.val) isH := by
  decide

theorem levelDesc12_facts_all :
    ∀ idx : Fin 26, ∀ ih : Bool,
      let m := 40 + idx.val
      let d1 := towerLevelDesc m ih 1
      let d2 := towerLevelDesc m ih 2
      d1.cShift = 0 ∧ d1.hiStart = m ∧ d1.loBits = d1.a ∧ d1.loBits ≤ m ∧ 34 ≤ d1.a ∧ d2.cShift = 0 := by
  decide

-- =====================================================================
-- Section 1: Conditioning Combinators & `evalTower1FifoNatParam` Unpacking
-- =====================================================================

/-- Exact pushforward identity for `Pr[P (f <$> c)] = Pr[P (f x)]`. -/
theorem prEvent_map_eq {α β : Type} (c : ProbComp α) (f : α → β) (P : β → Prop) :
    Pr{let y ← f <$> c}[P y] = Pr{let x ← c}[P (f x)] := by
  classical
  let _ : MeasurableSpace α := ⊤; have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace β := ⊤; have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  have hmf : (f <$> c) = (c >>= fun x => pure (f x)) := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hmf, prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
      ← lintegral_indicator_one MeasurableSet.of_discrete]
  refine lintegral_congr fun x => ?_
  rw [prEvent_pure]
  by_cases h : P (f x)
  · have hm : x ∈ ({x : α | P (f x)} : Set α) := h
    simp only [h, ↓reduceIte, Set.indicator_of_mem hm, Pi.one_apply]
  · have hnm : x ∉ ({x : α | P (f x)} : Set α) := h
    simp only [h, ↓reduceIte, Set.indicator_of_notMem hnm]

/-- Exact pushforward identity for `do let x ← c; pure (f x)`. -/
theorem prEvent_bind_pure_eq {α β : Type} (c : ProbComp α) (f : α → β) (P : β → Prop) :
    Pr{let y ← (do let x ← c; pure (f x))}[P y] = Pr{let x ← c}[P (f x)] := by
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using prEvent_map_eq c f P

/-- Two-branch probability conditioning combinator matching `PrimeTrialSpec.hpm_bound` verbatim:
if `Pr[¬G x] ≤ pBad` and `∀ x ∈ support c, G x → Pr[E (k x)] ≤ pCond`, then
`Pr[E (do x ← c; k x)] ≤ ENNReal.ofReal (min 1 (pBad + (1 - min 1 pBad) * min 1 pCond))`. -/
theorem prEvent_cond_good_le {α β : Type} (c : ProbComp α) (k : α → ProbComp β)
    (G : α → Prop) (E : β → Prop) {pBad pCond : ℝ}
    (hpBad_nn : 0 ≤ pBad) (hpCond_nn : 0 ≤ pCond)
    (hBad : Pr{let x ← c}[¬G x] ≤ ENNReal.ofReal pBad)
    (hGood : ∀ x, x ∈ support c → G x → Pr{let y ← k x}[E y] ≤ ENNReal.ofReal pCond) :
    Pr{let y ← (do let x ← c; k x)}[E y] ≤
      ENNReal.ofReal (min 1 (pBad + (1 - min 1 pBad) * min 1 pCond)) := by
  classical
  let _ : MeasurableSpace α := ⊤; have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace β := ⊤; have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  rcases le_total 1 (pBad + (1 - min 1 pBad) * min 1 pCond) with hle1 | hge1
  · rw [min_eq_left hle1, ENNReal.ofReal_one, prEvent_eq_evalDist_of_discrete]
    exact MeasureTheory.prob_le_one
  rw [min_eq_right hge1]
  set m : ℝ := min 1 pCond
  have hm_nn : 0 ≤ m := le_min zero_le_one hpCond_nn
  have hm_le1 : m ≤ 1 := min_le_left 1 pCond
  set q : ℝ := (Pr{let x ← c}[¬G x]).toReal
  have hq_le1_E : Pr{let x ← c}[¬G x] ≤ 1 := by
    rw [prEvent_eq_evalDist_of_discrete]; exact MeasureTheory.prob_le_one
  have hq_ne_top : Pr{let x ← c}[¬G x] ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq_le1_E
  have hq_ofReal : ENNReal.ofReal q = Pr{let x ← c}[¬G x] := ENNReal.ofReal_toReal hq_ne_top
  have hq_nn : 0 ≤ q := ENNReal.toReal_nonneg
  have hq_le1 : q ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hq_le1_E
    rwa [ENNReal.toReal_one] at this
  have hq_le_pBad : q ≤ min 1 pBad := le_min hq_le1 (by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad
    rwa [ENNReal.toReal_ofReal hpBad_nn] at this)
  have hG_add : Pr{let x ← c}[G x] + Pr{let x ← c}[¬G x] = 1 := by
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
    have hdisj : Disjoint ({x : α | G x} : Set α) {x : α | ¬G x} :=
      Set.disjoint_left.mpr fun x h1 h2 => h2 h1
    have hunion : ({x : α | G x} : Set α) ∪ {x : α | ¬G x} = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact em (G x)
    rw [← MeasureTheory.measure_union hdisj MeasurableSet.of_discrete, hunion, MeasureTheory.measure_univ]
  have hG_eq : Pr{let x ← c}[G x] = ENNReal.ofReal (1 - q) := by
    have h1 : ENNReal.ofReal (1 - q) + ENNReal.ofReal q = 1 := by
      rw [← ENNReal.ofReal_add (by linarith only [hq_le1]) hq_nn, sub_add_cancel, ENNReal.ofReal_one]
    rw [hq_ofReal] at h1
    exact (ENNReal.add_left_inj hq_ne_top).mp (hG_add.trans h1.symm)
  rw [prEvent_bind_eq_lintegral_of_discrete]
  have hlin_le : (∫⁻ x : α, Pr{let y ← k x}[E y] ∂𝒟[c]) ≤
      ∫⁻ x : α, (Set.indicator {x : α | ¬G x} (fun _ => (1 : ℝ≥0∞)) x +
        Set.indicator {x : α | G x} (fun _ => ENNReal.ofReal m) x) ∂𝒟[c] := by
    refine lintegral_mono_ae (evalDist.ae_of_forall_mem_support c _ MeasurableSet.of_discrete fun x hx => ?_)
    by_cases hGx : G x
    · have hm1 : x ∈ ({x : α | G x} : Set α) := hGx
      have hnm : x ∉ ({x : α | ¬G x} : Set α) := fun h => h hGx
      rw [Set.indicator_of_notMem hnm, Set.indicator_of_mem hm1, zero_add]
      dsimp only [m]
      rcases le_total 1 pCond with hp1 | hp1
      · rw [min_eq_left hp1, ENNReal.ofReal_one, prEvent_eq_evalDist_of_discrete]
        exact MeasureTheory.prob_le_one
      · rw [min_eq_right hp1]; exact hGood x hx hGx
    · have hm1 : x ∈ ({x : α | ¬G x} : Set α) := hGx
      have hnm : x ∉ ({x : α | G x} : Set α) := hGx
      rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hnm, add_zero, prEvent_eq_evalDist_of_discrete]
      exact MeasureTheory.prob_le_one
  refine hlin_le.trans ?_
  rw [lintegral_add_left Measurable.of_discrete,
      lintegral_indicator MeasurableSet.of_discrete, lintegral_const, one_mul, Measure.restrict_apply_univ,
      lintegral_indicator MeasurableSet.of_discrete, lintegral_const, Measure.restrict_apply_univ,
      ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete,
      ← hq_ofReal, hG_eq, mul_comm (ENNReal.ofReal m),
      ← ENNReal.ofReal_mul (by linarith only [hq_le1]),
      ← ENNReal.ofReal_add hq_nn (mul_nonneg (by linarith only [hq_le1]) hm_nn)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmono : q + (1 - q) * m ≤ min 1 pBad + (1 - min 1 pBad) * m := by
    nlinarith only [hq_le_pBad, hm_le1]
  have hp_le : min 1 pBad ≤ pBad := min_le_right 1 pBad
  linarith only [hmono, hp_le]

/-- Unpack `evalTowerLoop1Fifo eps n true K0` success into `eps (j - 1) (2 ^ (j - 3)) < 450000000`
for all `3 ≤ j ≤ n`. -/
private theorem evalTowerLoop1Fifo_ok_efc_lt (eps : Nat → Nat → Nat) :
    ∀ (n : Nat) (K : Nat),
      (evalTowerLoop1Fifo eps n true K).1 = true →
      ∀ j, 3 ≤ j → j ≤ n → eps (j - 1) (2 ^ (j - 3)) < 450000000 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hok j hj3 hjn
    have hok_false : ∀ (n2 K2 : Nat), (evalTowerLoop1Fifo eps n2 false K2).1 = false := by
      intro n2; induction n2 using Nat.strong_induction_on with
      | ind n2 ih2 =>
        intro K2; match n2 with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | r + 3 => unfold evalTowerLoop1Fifo; dsimp only; simp only [Bool.false_and]; exact ih2 (r + 2) (by omega) _
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | m' + 3 =>
      unfold evalTowerLoop1Fifo at hok; dsimp only at hok
      have hcur : eps (m' + 2) (2 ^ m') < 450000000 := by
        by_contra hge
        have hf : (true && decide (eps (m' + 2) (2 ^ m') < 450000000)) = false := by
          simp only [Bool.true_and, decide_eq_false_iff_not]; exact hge
        rw [hf, hok_false] at hok; cases hok
      have htrue : (true && decide (eps (m' + 2) (2 ^ m') < 450000000)) = true := by
        simp only [Bool.true_and, decide_eq_true_eq]; exact hcur
      rw [htrue] at hok
      by_cases hjeq : j = m' + 3
      · subst hjeq; simpa only [show m' + 3 - 1 = m' + 2 by omega, show m' + 3 - 3 = m' by omega] using hcur
      · exact ih (m' + 2) (by omega) _ hok j hj3 (by omega)

/-- Fast opaque bound `eps1FifoParam ... 1 2 ≤ powUp (ehFor e0_e9 chiNum) 1` without unfolding `buildCLists`. -/
private theorem eps1FifoParam_1_2_le_powUp1 (m chiNum e0_e9 d2_e9 : Nat) (isHeavy : Bool) :
    let cycLens := if isHeavy then [4, 4, 5] else [5, 6]
    let rRands := if isHeavy then [3, 1, 1] else [4, 1]
    let aList := if isHeavy then aHeavy1Fifo m else aLight1Fifo m
    let CLists := buildCLists m cycLens aList
    let c1 := cycLens.getD 0 0
    let c2 := cycLens.getD 1 0
    let primR2 : List (Nat × Nat) :=
      [(1, 1), (2, 1), (3, 2)] ++
      (if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
      (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ (c1 - 1))] else []) ++
      (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2 - 1))] else [])
    eps1FifoParam cycLens rRands CLists primR2 m chiNum e0_e9 d2_e9 1 2 ≤ powUp (ehFor e0_e9 chiNum) 1 := by
  intro cycLens rRands aList CLists c1 c2 primR2
  cases isHeavy
  · obtain ⟨cl0, cl1, hC⟩ : ∃ cl0 cl1 : List Nat, buildCLists m [5, 6] (aLight1Fifo m) = [cl0, cl1] := ⟨_, _, rfl⟩
    have hC' : CLists = [cl0, cl1] := hC
    rw [hC']
    dsimp only [cycLens, rRands, c1, c2, primR2]
    unfold eps1FifoParam
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow]
    rw [eps1FifoParam.findCycle.eq_def]
    simp only [Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul, Nat.reduceMod,
      Nat.reduceDiv, Nat.reduceLT, Bool.and_true, ↓reduceIte, List.find?_cons, beq_self_eq_true, decide_true]
    exact Nat.min_le_left _ _
  · obtain ⟨cl0, cl1, cl2, hC⟩ : ∃ cl0 cl1 cl2 : List Nat, buildCLists m [4, 4, 5] (aHeavy1Fifo m) = [cl0, cl1, cl2] :=
      ⟨_, _, _, rfl⟩
    have hC' : CLists = [cl0, cl1, cl2] := hC
    rw [hC']
    dsimp only [cycLens, rRands, c1, c2, primR2]
    unfold eps1FifoParam
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
      List.cons_append, List.nil_append, Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow]
    rw [eps1FifoParam.findCycle.eq_def]
    simp only [Nat.reduceLeDiff, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceMul, Nat.reduceMod,
      Nat.reduceDiv, Nat.reduceLT, Bool.and_true, ↓reduceIte, List.find?_cons, beq_self_eq_true, decide_true]
    exact Nat.min_le_left _ _

/-- Certified `evalTower1FifoNatParam` unpacking: extracts all strict smoothing bounds, `em1s1 < 10^18`,
`K2_c^2 * f2_c ≤ alpha_c`, and `K1_c ≤ (100001 / 100000) * alpha_c * K2_c`. -/
theorem evalTower1FifoNatParam_cert_bounds {m : Nat} (isHeavy : Bool)
    {chiNum e0_e9 d2_e9 : Nat}
    (hok :
      let cycLens := if isHeavy then [4, 4, 5] else [5, 6]
      let rRands := if isHeavy then [3, 1, 1] else [4, 1]
      let aList := if isHeavy then aHeavy1Fifo m else aLight1Fifo m
      (evalTower1FifoNatParam m cycLens rRands aList chiNum e0_e9 d2_e9).ok = true) :
    let cycLens := if isHeavy then [4, 4, 5] else [5, 6]
    let rRands := if isHeavy then [3, 1, 1] else [4, 1]
    let aList := if isHeavy then aHeavy1Fifo m else aLight1Fifo m
    let CLists := buildCLists m cycLens aList
    let c1 := cycLens.getD 0 0
    let c2 := cycLens.getD 1 0
    let primR2 : List (Nat × Nat) :=
      [(1, 1), (2, 1), (3, 2)] ++
      (if 4 ≤ rRands.getD 0 0 then [(4, 4)] else []) ++
      (if 1 ≤ rRands.getD 1 0 then [(c1 + 1, 2 ^ (c1 - 1))] else []) ++
      (if 1 ≤ rRands.getD 2 0 then [(c1 + c2 + 1, 2 ^ (c1 + c2 - 1))] else [])
    let eps := eps1FifoParam cycLens rRands CLists primR2 m chiNum e0_e9 d2_e9
    let cert := evalTower1FifoNatParam m cycLens rRands aList chiNum e0_e9 d2_e9
    (∀ j, 3 ≤ j → j ≤ cycLens.sum → eps (j - 1) (2 ^ (j - 3)) < 450000000) ∧
    cert.eden2_e9 < 450000000 ∧ cert.enum2_e9 < 450000000 ∧
    cert.eden1_e9 < 600000000 ∧ cert.enum1_e9 < 600000000 ∧
    cert.em1s1_e9 < 10 ^ 18 ∧
    cert.eden2_e9 = eps 1 1 ∧ cert.enum2_e9 = eps 2 2 ∧
    cert.eden1_e9 = ehFor e0_e9 chiNum ∧ cert.enum1_e9 = eps 1 1 ∧ cert.em1s1_e9 = eps 1 2 ∧
    (let f2_c := (mulUp (divUp (FP_SCALE + cert.enum2_e9) (FP_SCALE - cert.enum2_e9))
                        (divUp (FP_SCALE + cert.eden2_e9) (FP_SCALE - cert.eden2_e9)) : ℝ) / (FP_SCALE : ℝ)
     ((cert.K2_e9 : ℝ) / (FP_SCALE : ℝ)) ^ 2 * f2_c ≤ (cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) ∧
    ((1 : ℝ) ≤ (cert.K2_e9 : ℝ) / (FP_SCALE : ℝ) → (1 : ℝ) ≤ (cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ) →
      (cert.K1_e9 : ℝ) / (FP_SCALE : ℝ) ≤
        (100001 / 100000 : ℝ) * ((cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) * ((cert.K2_e9 : ℝ) / (FP_SCALE : ℝ))) := by
  intro cycLens rRands aList CLists c1 c2 primR2 eps cert
  have hok_p :
      (evalTowerLoop1Fifo eps cycLens.sum true (powUp (divUp (FP_SCALE + 210) (FP_SCALE - 210)) m)).1 = true ∧
      mulUp cert.K2_e9 cert.K2_e9 < 1950000000 ∧
      cert.eden2_e9 < 450000000 ∧ cert.enum2_e9 < 450000000 ∧
      cert.eden1_e9 < 600000000 ∧ cert.enum1_e9 < 600000000 := by
    dsimp only [cert, evalTower1FifoNatParam] at hok ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.1.1.1.1, hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩
  have hem1_lt : cert.em1s1_e9 < 10 ^ 18 := by
    have hlt_eh : ehFor e0_e9 chiNum < 600000000 := hok_p.2.2.2.2.1
    have hpow1 : powUp (ehFor e0_e9 chiNum) 1 = ehFor e0_e9 chiNum := by
      unfold powUp
      unfold powUpAux; dsimp only
      unfold powUpAux; dsimp only
      unfold mulUp FP_SCALE
      simp only [Nat.reduceBEq, Nat.reduceDiv, Nat.reduceMod, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      omega
    have hmin_le : eps 1 2 ≤ powUp (ehFor e0_e9 chiNum) 1 :=
      eps1FifoParam_1_2_le_powUp1 m chiNum e0_e9 d2_e9 isHeavy
    rw [hpow1] at hmin_le
    change eps 1 2 < 10 ^ 18
    omega
  refine ⟨evalTowerLoop1Fifo_ok_efc_lt eps cycLens.sum _ hok_p.1,
    hok_p.2.2.1, hok_p.2.2.2.1, hok_p.2.2.2.2.1, hok_p.2.2.2.2.2, hem1_lt,
    rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · dsimp only [cert, evalTower1FifoNatParam]
    set f2N := mulUp (divUp (FP_SCALE + eps 2 2) (FP_SCALE - eps 2 2)) (divUp (FP_SCALE + eps 1 1) (FP_SCALE - eps 1 1))
    set K2N := (evalTowerLoop1Fifo eps cycLens.sum true (powUp (divUp (FP_SCALE + 210) (FP_SCALE - 210)) m)).2
    have hsq : ((K2N : ℝ) / (FP_SCALE : ℝ)) ^ 2 ≤ (mulUp K2N K2N : ℝ) / (FP_SCALE : ℝ) := by
      rw [sq]; exact mulUp_sound K2N K2N
    exact (mul_le_mul_of_nonneg_right hsq (by unfold FP_SCALE; positivity)).trans (mulUp_sound (mulUp K2N K2N) f2N)
  · intro hK2_ge1 halpha_ge1
    have hK1_eq : cert.K1_e9 = mulUp cert.alpha_e9 cert.K2_e9 := rfl
    rw [hK1_eq]
    have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
    have hdiv_ub : (mulUp cert.alpha_e9 cert.K2_e9 : ℝ) ≤
        ((cert.alpha_e9 * cert.K2_e9 : Nat) : ℝ) / (FP_SCALE : ℝ) + 1 := by
      unfold mulUp
      have hnat : (cert.alpha_e9 * cert.K2_e9 + FP_SCALE - 1) / FP_SCALE ≤ (cert.alpha_e9 * cert.K2_e9) / FP_SCALE + 1 := by
        unfold FP_SCALE; omega
      have hR : (((cert.alpha_e9 * cert.K2_e9 + FP_SCALE - 1) / FP_SCALE : Nat) : ℝ) ≤
          (((cert.alpha_e9 * cert.K2_e9) / FP_SCALE : Nat) : ℝ) + 1 := by exact_mod_cast hnat
      exact hR.trans (add_le_add Nat.cast_div_le le_rfl)
    have hle_add : (mulUp cert.alpha_e9 cert.K2_e9 : ℝ) / (FP_SCALE : ℝ) ≤
        ((cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) * ((cert.K2_e9 : ℝ) / (FP_SCALE : ℝ)) + 1 / (FP_SCALE : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hdiv_ub hFP.le
      have hrew : (((cert.alpha_e9 * cert.K2_e9 : Nat) : ℝ) / (FP_SCALE : ℝ) + 1) / (FP_SCALE : ℝ) =
          ((cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) * ((cert.K2_e9 : ℝ) / (FP_SCALE : ℝ)) + 1 / (FP_SCALE : ℝ) := by
        push_cast; field_simp [hFP.ne']
      exact h1.trans_eq hrew
    have hprod_ge1 : (1 : ℝ) ≤ ((cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) * ((cert.K2_e9 : ℝ) / (FP_SCALE : ℝ)) :=
      one_le_mul_of_one_le_of_one_le halpha_ge1 hK2_ge1
    have h1_le : (1 : ℝ) / (FP_SCALE : ℝ) ≤ (1 / 100000 : ℝ) * (((cert.alpha_e9 : ℝ) / (FP_SCALE : ℝ)) * ((cert.K2_e9 : ℝ) / (FP_SCALE : ℝ))) := by
      have h0 : (1 : ℝ) / (FP_SCALE : ℝ) ≤ 1 / 100000 := by unfold FP_SCALE; norm_num
      nlinarith only [h0, hprod_ge1]
    linarith only [hle_add, h1_le]

-- =====================================================================
-- Section 2: `towerLvlMem` Shifted Smoothing & Banaszczyk Transfer
-- =====================================================================

/-- Exact `towerLvlMem (l + 1)` ↔ `cycleSublattice M (m - d.loBits)` bijection for `1 ≤ l ≤ L_f`. -/
private noncomputable def towerLvlMemEquiv {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (isHeavy : Bool) (alphas : Fin 3 → Nat)
    (hAlpha : ∀ c : Fin 3, c.val < (if isHeavy then 3 else 2) → 0 < alphas c ∧ alphas c < 2 ^ m)
    (l : Nat) (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy) :
    let d := towerLevelDesc m isHeavy l
    let cFin : Fin 3 := ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩
    have hc_lt : cFin.val < (if isHeavy then 3 else 2) := by
      have ht := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
      simp only [show 40 + (m - 40) = m by omega, show l - 1 + 1 = l by omega] at ht
      have hci : d.cycIdx < (if isHeavy then 3 else 2) := ht.2.2.2.1
      have hci3 : d.cycIdx < 3 := by cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hci <;> omega
      dsimp only [cFin]; rw [Nat.mod_eq_of_lt hci3]; exact hci
    let M := s12InvMod2Matrix hm40 hm65 (hAlpha cFin hc_lt).1 (hAlpha cFin hc_lt).2
    {v : Fin m → ℤ // v ∈ cycleSublattice M (m - d.loBits)} ≃
      {w : Fin m → ℤ // towerLvlMem m isHeavy alphas (l + 1) w} :=
  let d := towerLevelDesc m isHeavy l
  have hiff := towerLvlMem_iff_scaled_cycleSublattice hm40 hm65 isHeavy alphas hAlpha l hl1 hlL
  have h2c_ne : (2 ^ d.cShift : ℤ) ≠ 0 := by positivity
  { toFun := fun v => ⟨(2 ^ d.cShift : ℤ) • v.val, (hiff _).mpr ⟨v.val, v.property, rfl⟩⟩
    invFun := fun w => ⟨fun j => w.val j / (2 ^ d.cShift : ℤ), by
      rcases (hiff w.val).mp w.property with ⟨v, hv, hw⟩
      have heq : (fun j => w.val j / (2 ^ d.cShift : ℤ)) = v := funext fun j => by
        rw [hw, Pi.smul_apply, smul_eq_mul, Int.mul_ediv_cancel_left _ h2c_ne]
      rwa [heq]⟩
    left_inv := fun v => Subtype.ext (funext fun j => by
      dsimp only
      rw [Pi.smul_apply, smul_eq_mul, Int.mul_ediv_cancel_left _ h2c_ne])
    right_inv := fun w => Subtype.ext (funext fun j => by
      dsimp only
      rcases (hiff w.val).mp w.property with ⟨v, _, hw⟩
      rw [hw, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, Int.mul_ediv_cancel_left _ h2c_ne]) }

/-- Exact shifted smoothing bounds on `towerLvlMem m isHeavy alphas (l + 1)` at scale `s`. -/
theorem towerLvlMem_shifted_smoothing {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (isHeavy : Bool) (alphas : Fin 3 → Nat)
    (hAlpha : ∀ c : Fin 3, c.val < (if isHeavy then 3 else 2) → 0 < alphas c ∧ alphas c < 2 ^ m)
    (B_sup : Matrix (Fin m) (Fin m) ℝ) (hdet : B_sup.det ≠ 0)
    (l : Nat) (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy) {s : ℝ} (hs : 0 < s) (shift : Fin m → ℝ) :
    let d := towerLevelDesc m isHeavy l
    let cFin : Fin 3 := ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩
    have hc_lt : cFin.val < (if isHeavy then 3 else 2) := by
      have ht := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
      simp only [show 40 + (m - 40) = m by omega, show l - 1 + 1 = l by omega] at ht
      have hci : d.cycIdx < (if isHeavy then 3 else 2) := ht.2.2.2.1
      have hci3 : d.cycIdx < 3 := by cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hci <;> omega
      dsimp only [cFin]; rw [Nat.mod_eq_of_lt hci3]; exact hci
    let M := s12InvMod2Matrix hm40 hm65 (hAlpha cFin hc_lt).1 (hAlpha cFin hc_lt).2
    let B_lvl := ((2 ^ d.cShift : Nat) : ℝ) • B_sup
    let V := s ^ m / ((2 : ℝ) ^ (m - d.loBits) * |B_lvl.det|)
    let ε := dualGaussianMassNonzero B_lvl s + cycleExtraDualMass B_lvl M (m - d.loBits) s
    Summable (fun w : {w : Fin m → ℤ // towerLvlMem m isHeavy alphas (l + 1) w} =>
      gaussianRho s (B_sup.mulVec (liftZ w.val) + shift)) ∧
    V * (1 - ε) ≤ (∑' w : {w : Fin m → ℤ // towerLvlMem m isHeavy alphas (l + 1) w},
      gaussianRho s (B_sup.mulVec (liftZ w.val) + shift)) ∧
    (∑' w : {w : Fin m → ℤ // towerLvlMem m isHeavy alphas (l + 1) w},
      gaussianRho s (B_sup.mulVec (liftZ w.val) + shift)) ≤ V * (1 + ε) := by
  intro d cFin hc_lt M B_lvl V ε
  have hBlvl_det : B_lvl.det ≠ 0 := by
    dsimp only [B_lvl]; rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (by positivity)) hdet
  have hsm := cycleSublattice_smoothing_bounds (m := m) (C := m - d.loBits) (Nat.sub_le m d.loBits) B_lvl hBlvl_det M hs shift
  let e := towerLvlMemEquiv hm40 hm65 isHeavy alphas hAlpha l hl1 hlL
  have hval_eq : ∀ v : {v : Fin m → ℤ // v ∈ cycleSublattice M (m - d.loBits)},
      B_sup.mulVec (liftZ (e v).val) = B_lvl.mulVec (liftZ v.val) := fun v => by
    have hl : liftZ (e v).val = ((2 ^ d.cShift : Nat) : ℝ) • liftZ v.val := funext fun j => by
      change ((((2 ^ d.cShift : ℤ) • v.val) j : ℤ) : ℝ) = ((2 ^ d.cShift : Nat) : ℝ) * (v.val j : ℝ)
      rw [Pi.smul_apply, smul_eq_mul]
      push_cast; rfl
    rw [hl, Matrix.mulVec_smul]; dsimp only [B_lvl]; rw [Matrix.smul_mulVec]
  have hfun_eq : (fun v : {v : Fin m → ℤ // v ∈ cycleSublattice M (m - d.loBits)} =>
        gaussianRho s (B_sup.mulVec (liftZ (e v).val) + shift)) =
      (fun v => gaussianRho s (B_lvl.mulVec (liftZ v.val) + shift)) := funext fun v => by rw [hval_eq v]
  refine ⟨e.summable_iff.mp (by simpa only [Function.comp_def, hval_eq] using hsm.1), ?_, ?_⟩
  · rw [← e.tsum_eq, hfun_eq]; exact hsm.2.1
  · rw [← e.tsum_eq, hfun_eq]; exact hsm.2.2

/-- Exact `2 * u` rescaling identity:
`gaussianRho s (B *ᵥ liftZ (rep + 2 * u) + shift) = gaussianRho (s / 2) (B *ᵥ liftZ u + (1/2) • (B *ᵥ liftZ rep + shift))`. -/
theorem gaussianRho_shift_two_mul {m : Nat} (B : Matrix (Fin m) (Fin m) ℝ)
    {s : ℝ} (hs : 0 < s) (rep u : Fin m → ℤ) (shift : Fin m → ℝ) :
    gaussianRho s (B.mulVec (liftZ (fun j => rep j + 2 * u j)) + shift) =
      gaussianRho (s / 2) (B.mulVec (liftZ u) + (1 / 2 : ℝ) • (B.mulVec (liftZ rep) + shift)) := by
  have hl : liftZ (fun j => rep j + 2 * u j) = liftZ rep + (2 : ℝ) • liftZ u := funext fun j => by
    simp only [liftZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  rw [hl, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hvec : B.mulVec (liftZ rep) + (2 : ℝ) • B.mulVec (liftZ u) + shift =
      (2 : ℝ) • (B.mulVec (liftZ u) + (1 / 2 : ℝ) • (B.mulVec (liftZ rep) + shift)) := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hvec]; unfold gaussianRho; rw [vecSqNorm_smul]; congr 1; field_simp [hs.ne']

/-- Exact Banaszczyk Babai store-failure tail bound on `towerLvlMem (l + 1)` (`1 ≤ l ≤ L_f`):
`≤ Real.sqrt ((86 / 1000) ^ m)` with ZERO smoothing condition! -/
theorem towerLvlMem_babai_tail_le {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (isHeavy : Bool) (alphas : Fin 3 → Nat)
    (hAlpha : ∀ c : Fin 3, c.val < (if isHeavy then 3 else 2) → 0 < alphas c ∧ alphas c < 2 ^ m)
    (B_sup : Matrix (Fin m) (Fin m) ℝ) (hdet : B_sup.det ≠ 0)
    (l : Nat) (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy)
    {s_l : ℝ} (hs : 0 < s_l) (babaiL : Babai2MParams m)
    (hEnc : let d := towerLevelDesc m isHeavy l
      ∀ v : Fin m → ℤ,
        vecSqNorm (B_sup.mulVec (liftZ v)) ≤
          ((18 / 20 : ℝ) * Real.sqrt (m : ℝ) * (s_l / ((2 ^ d.shift : Nat) : ℝ))) ^ 2 →
        (∑ j : Fin m, (v j).natAbs) ≤ 2 ^ 60 ∧ (babaiL.encode v).isSome = true) :
    let d := towerLevelDesc m isHeavy l
    let Z := ∑' w : {w : Fin m → ℤ // towerLvlMem m isHeavy alphas (l + 1) w},
      gaussianRho s_l (B_sup.mulVec (liftZ w.val))
    (∑' w : {w : Fin m → ℤ // towerLvlMem m isHeavy alphas (l + 1) w},
      let v : Fin m → ℤ := fun j => w.val j / (2 ^ d.shift : ℤ)
      if (decide ((∑ j : Fin m, (v j).natAbs) ≤ 2 ^ 60) && (babaiL.encode v).isSome) = false then
        gaussianRho s_l (B_sup.mulVec (liftZ w.val)) / Z
      else 0) ≤ Real.sqrt ((86 / 1000 : ℝ) ^ m) := by
  intro d Z
  have htr := towerLevelDesc_transitions ⟨m - 40, by omega⟩ isHeavy ⟨l - 1, by omega⟩
  simp only [show 40 + (m - 40) = m by omega, show l - 1 + 1 = l by omega] at htr
  have hci : d.cycIdx < (if isHeavy then 3 else 2) := htr.2.2.2.1
  have hci3 : d.cycIdx < 3 := by cases isHeavy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hci <;> omega
  let cFin : Fin 3 := ⟨d.cycIdx % 3, Nat.mod_lt _ (by decide)⟩
  have hc_lt : cFin.val < (if isHeavy then 3 else 2) := by dsimp only [cFin]; rw [Nat.mod_eq_of_lt hci3]; exact hci
  let M := s12InvMod2Matrix hm40 hm65 (hAlpha cFin hc_lt).1 (hAlpha cFin hc_lt).2
  let B_lvl := ((2 ^ d.cShift : Nat) : ℝ) • B_sup
  have hBlvl_det : B_lvl.det ≠ 0 := by
    dsimp only [B_lvl]; rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero _ (by positivity)) hdet
  let e := towerLvlMemEquiv hm40 hm65 isHeavy alphas hAlpha l hl1 hlL
  have hval_eq : ∀ v : {v : Fin m → ℤ // v ∈ cycleSublattice M (m - d.loBits)},
      B_sup.mulVec (liftZ (e v).val) = B_lvl.mulVec (liftZ v.val) := fun v => by
    have hl : liftZ (e v).val = ((2 ^ d.cShift : Nat) : ℝ) • liftZ v.val := funext fun j => by
      change ((((2 ^ d.cShift : ℤ) • v.val) j : ℤ) : ℝ) = ((2 ^ d.cShift : Nat) : ℝ) * (v.val j : ℝ)
      rw [Pi.smul_apply, smul_eq_mul]
      push_cast; rfl
    rw [hl, Matrix.mulVec_smul]; dsimp only [B_lvl]; rw [Matrix.smul_mulVec]
  have hZ_eq : Z = ∑' v : {v : Fin m → ℤ // v ∈ cycleSublattice M (m - d.loBits)},
      gaussianRho s_l (B_lvl.mulVec (liftZ v.val)) := by
    dsimp only [Z]; rw [← e.tsum_eq]; exact tsum_congr fun v => by rw [hval_eq v]
  have hZ_pos : 0 < Z := by
    have hsm := towerLvlMem_shifted_smoothing hm40 hm65 isHeavy alphas hAlpha B_sup hdet l hl1 hlL hs 0
    have h0 : towerLvlMem m isHeavy alphas (l + 1) (fun _ => 0) := towerLvlMem_zero (l + 1)
    have hsumZ : Summable (fun w : {w : Fin m → ℤ // towerLvlMem m isHeavy alphas (l + 1) w} =>
        gaussianRho s_l (B_sup.mulVec (liftZ w.val))) := by simpa only [add_zero] using hsm.1
    exact lt_of_lt_of_le (gaussianRho_pos _ _) (hsumZ.le_tsum ⟨fun _ => 0, h0⟩ fun _ _ => (gaussianRho_pos _ _).le)
  have hdvd_sh : ∀ w : {w : Fin m → ℤ // towerLvlMem m isHeavy alphas (l + 1) w},
      ∀ j : Fin m, (2 ^ d.shift : ℤ) ∣ w.val j := fun w j => by
    have hw := w.property; unfold towerLvlMem at hw
    by_cases htop : towerLevels isHeavy < l + 1
    · rw [ite_eq_left htop] at hw
      have htopE := htr.2.2.2.2.2.1 (by omega)
      have hsh_eq : d.shift = towerTopShift isHeavy := htopE.1
      rw [hsh_eq]; exact hw j
    · rw [ite_eq_right htop, ite_eq_left (by omega : 2 ≤ l + 1)] at hw
      simp only [Nat.add_sub_cancel] at hw; exact hw.1 j
  have hfail_gt : ∀ w : {w : Fin m → ℤ // towerLvlMem m isHeavy alphas (l + 1) w},
      let v : Fin m → ℤ := fun j => w.val j / (2 ^ d.shift : ℤ)
      (decide ((∑ j : Fin m, (v j).natAbs) ≤ 2 ^ 60) && (babaiL.encode v).isSome) = false →
      ((9 / 10 : ℝ) * Real.sqrt (m : ℝ) * s_l) ^ 2 < vecSqNorm (B_sup.mulVec (liftZ w.val)) := fun w hfail => by
    by_contra hle; push Not at hle
    let v : Fin m → ℤ := fun j => w.val j / (2 ^ d.shift : ℤ)
    have h2sh_pos : (0 : ℤ) < (2 ^ d.shift : ℤ) := by positivity
    have hw_eq : w.val = (2 ^ d.shift : ℤ) • v := funext fun j => by
      rcases hdvd_sh w j with ⟨q, hq⟩
      dsimp only [v]; rw [Pi.smul_apply, smul_eq_mul, hq, Int.mul_ediv_cancel_left _ h2sh_pos.ne']
    have hnorm_v : vecSqNorm (B_sup.mulVec (liftZ v)) ≤
        ((18 / 20 : ℝ) * Real.sqrt (m : ℝ) * (s_l / ((2 ^ d.shift : Nat) : ℝ))) ^ 2 := by
      have hl : liftZ w.val = ((2 ^ d.shift : Nat) : ℝ) • liftZ v := funext fun j => by
        rw [hw_eq]; simp only [liftZ, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      rw [hl, Matrix.mulVec_smul, vecSqNorm_smul] at hle
      have h2R_pos : (0 : ℝ) < ((2 ^ d.shift : Nat) : ℝ) ^ 2 := by positivity
      have hrew : ((18 / 20 : ℝ) * Real.sqrt (m : ℝ) * (s_l / ((2 ^ d.shift : Nat) : ℝ))) ^ 2 =
          ((9 / 10 : ℝ) * Real.sqrt (m : ℝ) * s_l) ^ 2 / ((2 ^ d.shift : Nat) : ℝ) ^ 2 := by ring
      rw [hrew, le_div_iff₀ h2R_pos, mul_comm]; exact hle
    have ⟨hL1, hEncOk⟩ := hEnc v hnorm_v
    have htrue : (decide ((∑ j : Fin m, (v j).natAbs) ≤ 2 ^ 60) && (babaiL.encode v).isSome) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hL1, hEncOk⟩
    rw [htrue] at hfail; cases hfail
  have hsumZ : Summable (fun w : {w : Fin m → ℤ // towerLvlMem m isHeavy alphas (l + 1) w} =>
      gaussianRho s_l (B_sup.mulVec (liftZ w.val)) / Z) := by
    have hsm := towerLvlMem_shifted_smoothing hm40 hm65 isHeavy alphas hAlpha B_sup hdet l hl1 hlL hs 0
    exact (show Summable _ from by simpa only [add_zero] using hsm.1).div_const Z
  have hsumL : Summable (fun w : {w : Fin m → ℤ // towerLvlMem m isHeavy alphas (l + 1) w} =>
      let v : Fin m → ℤ := fun j => w.val j / (2 ^ d.shift : ℤ)
      if (decide ((∑ j : Fin m, (v j).natAbs) ≤ 2 ^ 60) && (babaiL.encode v).isSome) = false then
        gaussianRho s_l (B_sup.mulVec (liftZ w.val)) / Z
      else 0) :=
    Summable.of_nonneg_of_le
      (fun _ => by dsimp only; split_ifs <;> [exact div_nonneg (gaussianRho_pos _ _).le hZ_pos.le; exact le_rfl])
      (fun _ => by dsimp only; split_ifs <;> [exact le_rfl; exact div_nonneg (gaussianRho_pos _ _).le hZ_pos.le]) hsumZ
  have hsumR : Summable (fun w : {w : Fin m → ℤ // towerLvlMem m isHeavy alphas (l + 1) w} =>
      if ((9 / 10 : ℝ) * Real.sqrt (m : ℝ) * s_l) ^ 2 < vecSqNorm (B_sup.mulVec (liftZ w.val)) then
        gaussianRho s_l (B_sup.mulVec (liftZ w.val)) / Z
      else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> [exact div_nonneg (gaussianRho_pos _ _).le hZ_pos.le; exact le_rfl])
      (fun _ => by split_ifs <;> [exact le_rfl; exact div_nonneg (gaussianRho_pos _ _).le hZ_pos.le]) hsumZ
  have hle1 := hsumL.tsum_le_tsum (fun w => by
    dsimp only
    by_cases hf : (decide ((∑ j : Fin m, (w.val j / (2 ^ d.shift : ℤ)).natAbs) ≤ 2 ^ 60) &&
        (babaiL.encode (fun j => w.val j / (2 ^ d.shift : ℤ))).isSome) = false
    · rw [ite_eq_left hf, ite_eq_left (hfail_gt w hf)]
    · rw [ite_eq_right hf]; split_ifs <;> [exact div_nonneg (gaussianRho_pos _ _).le hZ_pos.le; exact le_rfl]) hsumR
  refine hle1.trans ?_
  rw [← e.tsum_eq]
  have hrew : (∑' v : {v : Fin m → ℤ // v ∈ cycleSublattice M (m - d.loBits)},
        if ((9 / 10 : ℝ) * Real.sqrt (m : ℝ) * s_l) ^ 2 < vecSqNorm (B_sup.mulVec (liftZ (e v).val)) then
          gaussianRho s_l (B_sup.mulVec (liftZ (e v).val)) / Z
        else 0) =
      ∑' v : {v : Fin m → ℤ // v ∈ cycleSublattice M (m - d.loBits)},
        if ((9 / 10 : ℝ) * Real.sqrt (m : ℝ) * s_l) ^ 2 < vecSqNorm (B_lvl.mulVec (liftZ v.val)) then
          gaussianRho s_l (B_lvl.mulVec (liftZ v.val)) /
            (∑' v' : {v' : Fin m → ℤ // v' ∈ cycleSublattice M (m - d.loBits)}, gaussianRho s_l (B_lvl.mulVec (liftZ v'.val)))
        else 0 := tsum_congr fun v => by rw [hval_eq v, hZ_eq]
  rw [hrew]
  exact cycleSublattice_banaszczyk_tail_le (Nat.sub_le m d.loBits) B_lvl hBlvl_det M hs

-- =====================================================================
-- Section 3: Downward `K` Recursion & Opaque `GoodTowerData` Reduction
-- =====================================================================

noncomputable def towerKRec (Lf : Nat) (KTop : ℝ) (efc : Nat → ℝ) : Nat → ℝ
  | l =>
    if _h : Lf ≤ l then KTop
    else if _h2 : 2 ≤ l then
      let Kp := towerKRec Lf KTop efc (l + 1)
      Kp ^ 2 * ((1 + efc (l + 1)) / (1 - efc (l + 1)))
    else 1
termination_by l => Lf - l
decreasing_by omega

theorem towerKRec_top (Lf : Nat) (KTop : ℝ) (efc : Nat → ℝ) :
    towerKRec Lf KTop efc Lf = KTop := by
  unfold towerKRec; simp only [le_refl, ↓reduceDIte]

theorem towerKRec_step (Lf : Nat) (KTop : ℝ) (efc : Nat → ℝ) {l : Nat}
    (hl3 : 3 ≤ l) (hlL : l ≤ Lf) :
    towerKRec Lf KTop efc (l - 1) =
      (towerKRec Lf KTop efc l) ^ 2 * ((1 + efc l) / (1 - efc l)) := by
  conv_lhs => unfold towerKRec
  have h1 : ¬(Lf ≤ l - 1) := by omega
  have h2 : 2 ≤ l - 1 := by omega
  have h3 : l - 1 + 1 = l := by omega
  simp only [h1, h2, h3, ↓reduceDIte]

theorem towerKRec_bounds (Lf : Nat) {KTop : ℝ} {efc : Nat → ℝ}
    (hKTop : 1 ≤ KTop) (hefc : ∀ j, 3 ≤ j → j ≤ Lf → 0 ≤ efc j ∧ efc j < 1) :
    ∀ l, 2 ≤ l → l ≤ Lf →
      1 ≤ towerKRec Lf KTop efc l ∧
      (3 ≤ l → towerKRec Lf KTop efc l ≤ towerKRec Lf KTop efc (l - 1)) := by
  intro l hl2 hlL
  induction hgap : Lf - l generalizing l with
  | zero =>
    have hl_eq : l = Lf := by omega
    rw [hl_eq]
    refine ⟨by rw [towerKRec_top]; exact hKTop, fun hl3 => ?_⟩
    rw [towerKRec_step Lf KTop efc hl3 le_rfl, towerKRec_top]
    have ⟨he0, he1⟩ := hefc Lf hl3 le_rfl
    have hfrac : 1 ≤ (1 + efc Lf) / (1 - efc Lf) := (one_le_div (by linarith only [he1])).mpr (by linarith only [he0])
    have hsq : KTop ≤ KTop ^ 2 := by nlinarith only [hKTop]
    exact hsq.trans (le_mul_of_one_le_right (sq_nonneg KTop) hfrac)
  | succ g ih =>
    have hnext := ih (l + 1) (by omega) (by omega) (by omega)
    have hstep : towerKRec Lf KTop efc l =
        (towerKRec Lf KTop efc (l + 1)) ^ 2 * ((1 + efc (l + 1)) / (1 - efc (l + 1))) := by
      simpa only [Nat.add_sub_cancel] using towerKRec_step Lf KTop efc (l := l + 1) (by omega) (by omega)
    have ⟨he0, he1⟩ := hefc (l + 1) (by omega) (by omega)
    have hfrac : 1 ≤ (1 + efc (l + 1)) / (1 - efc (l + 1)) :=
      (one_le_div (by linarith only [he1])).mpr (by linarith only [he0])
    have hK_ge1 : 1 ≤ towerKRec Lf KTop efc l := by
      rw [hstep]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnext.1) hfrac
    refine ⟨hK_ge1, fun hl3 => ?_⟩
    rw [towerKRec_step Lf KTop efc hl3 hlL]
    have ⟨he0', he1'⟩ := hefc l hl3 hlL
    have hfrac' : 1 ≤ (1 + efc l) / (1 - efc l) :=
      (one_le_div (by linarith only [he1'])).mpr (by linarith only [he0'])
    have hsq : towerKRec Lf KTop efc l ≤ (towerKRec Lf KTop efc l) ^ 2 := by nlinarith only [hK_ge1]
    exact hsq.trans (le_mul_of_one_le_right (sq_nonneg _) hfrac')

theorem towerKRec_le_K2 (Lf : Nat) {KTop : ℝ} {efc : Nat → ℝ}
    (hKTop : 1 ≤ KTop) (hefc : ∀ j, 3 ≤ j → j ≤ Lf → 0 ≤ efc j ∧ efc j < 1) :
    ∀ l, 2 ≤ l → l ≤ Lf → towerKRec Lf KTop efc l ≤ towerKRec Lf KTop efc 2 := by
  intro l hl2 hlL
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases hl1 : l = 1
    · subst hl1; exact le_rfl
    · have h1 := (towerKRec_bounds Lf hKTop hefc (l + 1) (by omega) hlL).2 (by omega)
      simp only [Nat.add_sub_cancel] at h1
      exact h1.trans (ih (by omega) (by omega))

/-- Opaque `GoodTowerData` numeric assembly: combines `towerRunModel_good_trial_miss_le`,
Chebyshev cap, `lvl1MissBound_le_exp_E1000`, `babaiBound_le_6e_6`, `warmup_term_le_1e_6`,
and `klein_tail_le_1e_6` without EVER unfolding the `GoodTowerData` proof fields! -/
theorem goodTowerData_miss_le_core {cfg : TowerConfig} {sb : Nat}
    {isShort : (Fin cfg.m → Int) → Bool} (G : GoodTowerData cfg sb isShort)
    {isHeavy isScaleA : Bool} {pIdx : Nat} {B_norm : Matrix (Fin cfg.m) (Fin cfg.m) ℝ}
    (S : PrimeTrialSpec cfg.m B_norm) (hS_H : S.isHeavy = isHeavy) (hS_A : S.isScaleA = isScaleA) (hS_p : S.pIdx = pIdx)
    (hm40 : 40 ≤ cfg.m) (hm65 : cfg.m ≤ 65)
    (hLf : cfg.L_f = towerLevels isHeavy)
    (hcap : cfg.fifoCap = if isHeavy then 127 else 109)
    (hwarm2 : cfg.warm2 = towerWarmupDraws cfg.m isHeavy 2)
    (hdesc : ∀ l, 1 ≤ l → l ≤ cfg.L_f → (cfg.desc l).a = (towerLevelDesc cfg.m isHeavy l).a)
    (hN1_eq : cfg.n1Outer * cfg.n1Inner = opt5CN1Total cfg.m isHeavy isScaleA pIdx)
    (hN1_le_max : cfg.n1Outer * cfg.n1Inner ≤ opt5CMaxN1 cfg.m isHeavy)
    (hKleinDom : ∀ j < cfg.m, KleinParamDomOk (cfg.params_klein j))
    {sched1 sched2 : Nat} (hcalls_eq : towerRunMaxKleinCalls cfg = maxTowerRunKleinCalls cfg.m isHeavy sched1 sched2)
    (hsched14 : 10 ^ 14 ≤ cfg.m * maxTowerRunKleinCalls cfg.m isHeavy sched1 sched2)
    (hcalls_tcap : maxTowerRunKleinCalls cfg.m isHeavy sched1 sched2 ≤ (dimParams cfg.m).tCap)
    {K2_c f2_c alpha_c K1_c L0_c A0_c rhoP eden2R : ℝ}
    (hK2_le : G.K 2 ≤ K2_c)
    (hK2_cap : G.K 2 ≤ if isHeavy then 118 / 100 else 11605 / 10000)
    (hK_le_K2 : ∀ l, 2 ≤ l → l ≤ cfg.L_f → G.K l ≤ G.K 2)
    (hf2_ge1 : 1 ≤ G.f2) (hf2_le : G.f2 ≤ f2_c)
    (halpha_le14 : G.alpha ≤ 14)
    (halpha_c : K2_c ^ 2 * f2_c ≤ alpha_c)
    (hK1_c_pos : 0 < K1_c) (hK1_c_ub : K1_c ≤ (100001 / 100000 : ℝ) * alpha_c * K2_c)
    (hA0_le : G.A0 ≤ A0_c)
    (hL0_nn : 0 ≤ L0_c) (hrhoP_nn : 0 ≤ rhoP)
    (hS_num : L0_c * rhoP ≤ G.S_ideal / (G.K 2 ^ 3 * G.f2) ^ 2)
    (hE_lb : ((S.E1000 : ℝ) / 1000) * (100001 / 100000 : ℝ) ≤
      (L0_c * rhoP) * (((opt5CN1Total cfg.m isHeavy isScaleA pIdx - 1 : Nat) : ℝ) ^ 2) /
        (((1 + K1_c) * alpha_c / K1_c) * ((opt5CN1Total cfg.m isHeavy isScaleA pIdx - 1 : Nat) : ℝ) +
          4 * (alpha_c ^ 2 / K1_c) * A0_c))
    (heden2_0 : 0 ≤ eden2R)
    (heden2_warm : eden2R ≤ (if isHeavy then 826 / 10000 else 743 / 10000) + (warmupT2Up10k cfg.m isHeavy : ℝ) / 10000)
    (hqMin2_eq : G.qMin2 = ((1 - eden2R) / (1 + eden2R)) / ((2 ^ (towerLevelDesc cfg.m isHeavy 2).a : Nat) : ℝ))
    (hK2_cert_eq : K2_c = ((evalTower1FifoNatParam cfg.m (if isHeavy then [4, 4, 5] else [5, 6])
        (if isHeavy then [3, 1, 1] else [4, 1]) (if isHeavy then aHeavy1Fifo cfg.m else aLight1Fifo cfg.m)
        (if isHeavy then chiHeavy1Fifo cfg.m else chiLight1Fifo cfg.m) S.e0_e9 S.d2_e9).K2_e9 : ℝ) / (FP_SCALE : ℝ))
    (hbab_le : ∀ l, 1 ≤ l → l ≤ cfg.L_f → G.babaiTail l ≤ Real.sqrt ((86 / 1000 : ℝ) ^ cfg.m)) :
    let B_one := chebTickBudget (cfg.m * maxTowerRunKleinCalls cfg.m isHeavy sched1 sched2)
    Pr{let r ← towerRunModel cfg G.hm1 isShort (TowerArenaState.empty cfg.m) (B_one + 5)}[r.1 ≠ 1] ≤
      ENNReal.ofReal (Real.exp (-((S.E1000 : ℝ) / 1000)) + (S.u100k : ℝ) / 100000) := by
  intro B_one
  have hLf4 := G.hValid.hLf4
  have hK2_ge1 : 1 ≤ G.K 2 := G.hK_ge1 2 le_rfl (by omega)
  have hK2_pos : 0 < G.K 2 := lt_of_lt_of_le zero_lt_one hK2_ge1
  have hK2_118 : G.K 2 ≤ 118 / 100 := by
    cases isHeavy <;> simp only [↓reduceIte, Bool.false_eq_true] at hK2_cap <;> linarith only [hK2_cap]
  have hGood := G.towerRunModel_good_trial_miss_le (B := B_one) (Q := B_one + 5) le_rfl
  have hdom := towerRunModel_paddedTickDom (cfg := cfg) G.hValid G.hm1 hKleinDom isShort (B_one + 5)
  rw [hcalls_eq] at hdom
  have hreTick_ev :
      Pr{let r ← towerRunModel cfg G.hm1 isShort (TowerArenaState.empty cfg.m) (B_one + 5)}[
        B_one < (B_one + 5) - r.2.2.2] =
      Pr{let r ← reTick4 <$> towerRunModel cfg G.hm1 isShort (TowerArenaState.empty cfg.m) (B_one + 5)}[
        B_one < (B_one + 5) - r.2] := by
    rw [prEvent_map_eq]; rfl
  have hov_le : Pr{let r ← towerRunModel cfg G.hm1 isShort (TowerArenaState.empty cfg.m) (B_one + 5)}[
        B_one < (B_one + 5) - r.2.2.2] ≤ ENNReal.ofReal (3 / 10 ^ 12) := by
    rw [hreTick_ev]
    exact (prEvent_ticks_gt_chebyshev_cap (le_trans (by decide) hsched14) (chebTickBudget_ge_real _) hdom).trans
      (ENNReal.ofReal_le_ofReal (cheb_cap_lt_3e_12 hsched14))
  refine hGood.trans ((add_le_add hov_le le_rfl).trans ?_)
  have hnn_rhs : 0 ≤ G.lvl1MissBound + G.uf2Bound + G.babaiBound +
      (towerRunMaxKleinCalls cfg : ℝ) * (2 : ℝ) ^ (-126 : ℤ) := by
    have h1 : 0 ≤ G.lvl1MissBound := (Real.exp_pos _).le
    have h2 : 0 ≤ G.uf2Bound := by
      unfold GoodTowerData.uf2Bound; dsimp only
      have hlam0 : 0 < G.K 2 ^ 2 / 2 := by positivity
      have hlam1 : G.K 2 ^ 2 / 2 < 1 := by have := G.hR2_lt2; linarith only [this]
      have hpm1 : G.qMin2 / G.K 2 ≤ 1 := by
        have c0 : Fin (2 ^ (cfg.desc 2).a) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
        exact (div_le_one hK2_pos).mpr ((G.hq2_cos_ge c0).trans ((G.idealCoset_le_one 2 (by decide) (by omega) c0).trans hK2_ge1))
      have hbase_nn : 0 ≤ 1 - (1 - G.K 2 ^ 2 / 2) * (G.qMin2 / G.K 2) := by
        have hprod : (1 - G.K 2 ^ 2 / 2) * (G.qMin2 / G.K 2) ≤ 1 :=
          (mul_le_of_le_one_right (by linarith only [hlam1]) hpm1).trans (by linarith only [hlam0])
        linarith only [hprod]
      positivity
    have h3 : 0 ≤ G.babaiBound := by
      unfold GoodTowerData.babaiBound
      refine add_nonneg (add_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (G.babaiUnit_nn (by decide)) (mul_nonneg (G.KStore_nn (by decide) (by omega)) (G.hbabai_nn 2 (by decide) (by omega)))))
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (G.babaiUnit_nn (by decide)) (mul_nonneg (G.KStore_nn le_rfl (by omega)) (G.hbabai_nn 1 le_rfl (by omega))))))
        (Finset.sum_nonneg fun j hj => by
          have ⟨hj3, hjL⟩ := Finset.mem_Icc.mp hj
          exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (G.babaiUnit_nn (by omega)) (mul_nonneg (G.KStore_nn (by omega) hjL) (G.hbabai_nn j (by omega) hjL))))
    linarith only [h1, h2, h3, show (0 : ℝ) ≤ (towerRunMaxKleinCalls cfg : ℝ) * (2 : ℝ) ^ (-126 : ℤ) by positivity]
  rw [← ENNReal.ofReal_add (by norm_num) hnn_rhs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hL1_le : G.lvl1MissBound ≤ Real.exp (-((S.E1000 : ℝ) / 1000)) := by
    unfold GoodTowerData.lvl1MissBound
    rw [hN1_eq, G.halpha_def, G.hKspan_def]
    exact lvl1MissBound_le_exp_E1000 hK2_ge1 hK2_le hf2_ge1 hf2_le halpha_c
      hK1_c_pos hK1_c_ub G.hA0_pos hA0_le hL0_nn hrhoP_nn hS_num hE_lb
  have hBab_le : G.babaiBound ≤ 6 / 10 ^ 6 :=
    babaiBound_le_6e_6 G hm40 hm65 hLf hwarm2 hdesc hN1_le_max hbab_le
      (fun l hl2 hlL => (hK_le_K2 l hl2 hlL).trans hK2_118) halpha_le14
  have hwarm := warmup_term_le_1e_6 hm40 hm65 isHeavy hK2_ge1 hK2_cap heden2_0 heden2_warm
  have hR2_le : G.K 2 ^ 2 ≤ (118 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hK2_pos.le hK2_118 2
  have hlam2_le : G.K 2 ^ 2 / 2 ≤ K2_c ^ 2 / 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hK2_pos.le hK2_le 2) (by norm_num)
  have hcoeff4 : (G.K 2 ^ 2 / 2 / (1 - G.K 2 ^ 2 / 2)) * G.K 2 ^ 2 ≤ 4 := by
    have h1ml : 0 < 1 - G.K 2 ^ 2 / 2 := by nlinarith only [hR2_le]
    rw [div_mul_eq_mul_div, div_le_iff₀ h1ml]; nlinarith only [hR2_le]
  have ha2_eq : (cfg.desc 2).a = (towerLevelDesc cfg.m isHeavy 2).a := hdesc 2 (by decide) (by omega)
  have huf2_split : G.uf2Bound ≤
      ((opt5CN1Total cfg.m isHeavy isScaleA pIdx + 4 * 2 ^ (towerLevelDesc cfg.m isHeavy 2).a : Nat) : ℝ) *
        (K2_c ^ 2 / 2) ^ (if isHeavy then 127 else 109) + 1 / 10 ^ 6 := by
    unfold GoodTowerData.uf2Bound; dsimp only
    rw [hN1_eq, hcap, hwarm2, ha2_eq, hqMin2_eq, mul_add]
    have h2cast : (2 : ℝ) ^ (towerLevelDesc cfg.m isHeavy 2).a = ((2 ^ (towerLevelDesc cfg.m isHeavy 2).a : Nat) : ℝ) := by
      push_cast; rfl
    rw [h2cast]
    have hpow_le : (G.K 2 ^ 2 / 2) ^ (if isHeavy then 127 else 109) ≤
        (K2_c ^ 2 / 2) ^ (if isHeavy then 127 else 109) :=
      pow_le_pow_left₀ (by positivity) hlam2_le _
    have h1 : (G.K 2 ^ 2 / 2 / (1 - G.K 2 ^ 2 / 2)) * ((2 ^ (towerLevelDesc cfg.m isHeavy 2).a : Nat) : ℝ) *
        (G.K 2 ^ 2 * (G.K 2 ^ 2 / 2) ^ (if isHeavy then 127 else 109)) ≤
        4 * ((2 ^ (towerLevelDesc cfg.m isHeavy 2).a : Nat) : ℝ) * (K2_c ^ 2 / 2) ^ (if isHeavy then 127 else 109) := by
      rw [show (G.K 2 ^ 2 / 2 / (1 - G.K 2 ^ 2 / 2)) * ((2 ^ (towerLevelDesc cfg.m isHeavy 2).a : Nat) : ℝ) *
            (G.K 2 ^ 2 * (G.K 2 ^ 2 / 2) ^ (if isHeavy then 127 else 109)) =
          ((G.K 2 ^ 2 / 2 / (1 - G.K 2 ^ 2 / 2)) * G.K 2 ^ 2) * ((2 ^ (towerLevelDesc cfg.m isHeavy 2).a : Nat) : ℝ) *
            (G.K 2 ^ 2 / 2) ^ (if isHeavy then 127 else 109) by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hcoeff4 (by positivity)) hpow_le (by positivity) (by positivity)
    have h2 : (opt5CN1Total cfg.m isHeavy isScaleA pIdx : ℝ) * (G.K 2 ^ 2 / 2) ^ (if isHeavy then 127 else 109) ≤
        (opt5CN1Total cfg.m isHeavy isScaleA pIdx : ℝ) * (K2_c ^ 2 / 2) ^ (if isHeavy then 127 else 109) :=
      mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
    dsimp only at hwarm
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hwarm, h1, h2]
  have hKlein_le : (towerRunMaxKleinCalls cfg : ℝ) * (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 10 ^ 6 :=
    klein_tail_le_1e_6 hm40 hm65 (hcalls_eq ▸ hcalls_tcap)
  have huf2_cert := S.huf2_le
  dsimp only at huf2_cert
  rw [hS_H, hS_A, hS_p, ← hK2_cert_eq] at huf2_cert
  linarith only [hL1_le, hBab_le, huf2_split, hKlein_le, huf2_cert]

end Submission.Tower
