import Submission.Tower.TrialLoopModel
import Submission.Tower.TowerTrialProb
import Submission.Tower.TowerTickCapProb

/-!
# Outer Sweep & Flag-Pair Probability Helpers (`FullProgramProbHelpers`)

Provides the complete, zero-`sorry` outer-sweep probability decoupling infrastructure for
`Submission.Tower.FullProgramProb`:
1. **`drawFlagPairs` Exact Uniformity & Zero-Abort Tail:**
   - `prEvent_drawFlagPair_mod_eq`: exact uniformity of `(r0 + r1 * 2^64) % 2^m` (`m ≤ 128`).
   - `prEvent_drawFlagPairs_event`: exact joint uniformity over `(ZMod (2^m))^n`.
   - `prEvent_drawFlagPairs_zero_le`: `Pr[∃ c < n, alphas[c] = 0] ≤ n / 2^m`.
2. **Pure `ProbComp` Fuel-Shift, Domination & Monotonicity Combinators:**
   - `oneTrialModel_code_01`, `runTrialsModel_code_01`, `runPhaseModel_code_01`.
   - `oneTrialModel_fuelShiftInv`, `runTrialsModel_fuelShiftInv`, `runPhaseModel_fuelShiftInv`.
   - `oneTrialModel_paddedTickDom`, `runTrialsModel_paddedTickDom`, `runPhaseModel_paddedTickDom`.
   - `oneTrialModel_ov_le`: Chebyshev overflow bound `≤ ENNReal.ofReal (3 / 10^12)`.
3. **Outer-Sweep Prefix Decoupling & Master Good-Prime Reduction:**
   - `runTrialsModel_eq_iterTrials`.
   - `runPhaseModel_miss_le_tail`: peels off `k` prefix primes with exact fuel decoupling.
   - `fullSweepModel_miss_le_of_good_prime`: reduces `Pr[fullSweepModel C = false]` directly
     to `(pMiss_one)^18 + 20 * ENNReal.ofReal (3 / 10^12)` at ANY good prime!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators ENNReal
open OracleComp MeasureTheory ProbabilityTheory SampleableType
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open Submission.Common Submission.Babai Submission.Klein Submission.Math.ProthPrimes Submission.Math.ChebyshevCap

-- =====================================================================
-- Section 1: `drawFlagPairs` Exact Uniformity & Zero-Abort Tail
-- =====================================================================

/-- Extract the `m`-bit multiplier `alpha` from a sampled pair `(r0, r1)`. -/
def flagPairAlpha (m : Nat) (pr : BitVec 64 × BitVec 64) : Nat :=
  (pr.1.toNat + pr.2.toNat * 2 ^ 64) % 2 ^ m

/-- Exact single-pair uniformity: for `m ≤ 128`, `flagPairAlpha m (r0, r1)` is exact uniform on `Fin (2^m)`. -/
theorem prEvent_drawFlagPair_alpha_eq {m : Nat} (hm : m ≤ 128) (y : Nat) :
    Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
       let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[
         flagPairAlpha m (r0, r1) = y] =
      if y < 2 ^ m then ((2 ^ m : Nat) : ℝ≥0∞)⁻¹ else 0 := by
  let _ : MeasurableSpace (BitVec 64) := ⊤
  have : DiscreteMeasurableSpace (BitVec 64) := ⟨fun _ => trivial⟩
  have h128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
  by_cases hy : y < 2 ^ m
  · simp only [hy, ↓reduceIte]
    by_cases h64 : m ≤ 64
    · have hmod : ∀ r0 r1 : BitVec 64, flagPairAlpha m (r0, r1) = r0.toNat % 2 ^ m := fun r0 r1 => by
        unfold flagPairAlpha
        obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 h64
        rw [hq, show r0.toNat + r1.toNat * (2 ^ m * q) = r0.toNat + (r1.toNat * q) * 2 ^ m by ring,
            Nat.add_mul_mod_self_right]
      have hrew :
          Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
             let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[flagPairAlpha m (r0, r1) = y] =
          Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[r0.toNat % 2 ^ m = y] := by
        rw [prEvent_bind _ _ Measurable.of_discrete, prEvent_eq_evalDist_of_discrete]
        trans ∫⁻ r0 : BitVec 64, Set.indicator {r0 : BitVec 64 | r0.toNat % 2 ^ m = y} (fun _ => 1) r0 ∂𝒟[$ᵗ BitVec 64]
        · refine lintegral_congr fun r0 => ?_
          rw [prEvent_congr _ _ _ (fun r1 => by rw [hmod]), prEvent_eq_evalDist_of_discrete]
          by_cases h : r0.toNat % 2 ^ m = y
          · simp only [h, Set.ofPred_true, MeasureTheory.measure_univ, Set.mem_ofPred_eq, Set.indicator_of_mem]
          · simp only [h, Set.ofPred_false, MeasureTheory.measure_empty, Set.mem_ofPred_eq, not_false_eq_true, Set.indicator_of_notMem]
        · rw [lintegral_indicator MeasurableSet.of_discrete, lintegral_const, one_mul, Measure.restrict_apply_univ]
      rw [hrew, prEvent_bv64_mod_two_pow h64 y, ite_eq_left hy]
    · have hiff : ∀ r0 r1 : BitVec 64,
          flagPairAlpha m (r0, r1) = y ↔
            r0.toNat % 2 ^ 64 = y % 2 ^ 64 ∧ r1.toNat % 2 ^ (m - 64) = y / 2 ^ 64 := fun r0 r1 => by
        unfold flagPairAlpha
        have hr0 := r0.isLt
        have hmEq : 2 ^ m = 2 ^ 64 * 2 ^ (m - 64) := by
          rw [← Nat.pow_add, show 64 + (m - 64) = m by omega]
        have hdm := (Nat.div_add_mod' r1.toNat (2 ^ (m - 64))).symm
        have hmodEq : (r0.toNat + r1.toNat * 2 ^ 64) % 2 ^ m =
            r0.toNat + (r1.toNat % 2 ^ (m - 64)) * 2 ^ 64 := by
          rw [hmEq]
          have hrew : r0.toNat + r1.toNat * 2 ^ 64 =
              (r0.toNat + r1.toNat % 2 ^ (m - 64) * 2 ^ 64) +
              (r1.toNat / 2 ^ (m - 64)) * (2 ^ 64 * 2 ^ (m - 64)) := by
            conv_lhs => arg 2; arg 1; rw [hdm]
            ring
          rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
          have hlt : r1.toNat % 2 ^ (m - 64) < 2 ^ (m - 64) := Nat.mod_lt _ (Nat.two_pow_pos _)
          have hmul : (r1.toNat % 2 ^ (m - 64) + 1) * 2 ^ 64 ≤ 2 ^ (m - 64) * 2 ^ 64 :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (m - 64))] at hmul; omega
        rw [hmodEq, Nat.mod_eq_of_lt hr0]
        constructor
        · intro hEq
          have h0 := congrArg (· % 2 ^ 64) hEq
          have h1 := congrArg (· / 2 ^ 64) hEq
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0] at h0
          rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hr0, Nat.zero_add] at h1
          exact ⟨h0, h1⟩
        · rintro ⟨h0, h1⟩
          rw [h0, h1, Nat.mul_comm]; exact Nat.mod_add_div y (2 ^ 64)
      have hindep :
          Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
             let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[
               r0.toNat % 2 ^ 64 = y % 2 ^ 64 ∧ r1.toNat % 2 ^ (m - 64) = y / 2 ^ 64] =
          Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[r0.toNat % 2 ^ 64 = y % 2 ^ 64] *
          Pr{let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[r1.toNat % 2 ^ (m - 64) = y / 2 ^ 64] := by
        classical
        rw [prEvent_bind _ _ Measurable.of_discrete]
        have hfn : (fun r0 : BitVec 64 =>
            Pr{let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[
              r0.toNat % 2 ^ 64 = y % 2 ^ 64 ∧ r1.toNat % 2 ^ (m - 64) = y / 2 ^ 64]) =
            Set.indicator {r0 | r0.toNat % 2 ^ 64 = y % 2 ^ 64}
              (fun _ => Pr{let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[r1.toNat % 2 ^ (m - 64) = y / 2 ^ 64]) := by
          funext r0
          by_cases h : r0.toNat % 2 ^ 64 = y % 2 ^ 64
          · have hm' : r0 ∈ ({r0 : BitVec 64 | r0.toNat % 2 ^ 64 = y % 2 ^ 64} : Set (BitVec 64)) := h
            simp only [Set.indicator_of_mem hm', h, true_and]
          · have hnm' : r0 ∉ ({r0 : BitVec 64 | r0.toNat % 2 ^ 64 = y % 2 ^ 64} : Set (BitVec 64)) := h
            simp only [Set.indicator_of_notMem hnm', h, false_and]
            rw [prEvent_eq_evalDist_of_discrete]; simp only [Set.ofPred_false, MeasureTheory.measure_empty]
        rw [hfn, lintegral_indicator MeasurableSet.of_discrete, lintegral_const,
            Measure.restrict_apply_univ, ← prEvent_eq_evalDist_of_discrete, mul_comm]
      have hstep :
          Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
             let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[flagPairAlpha m (r0, r1) = y] =
          Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
             let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[
               r0.toNat % 2 ^ 64 = y % 2 ^ 64 ∧ r1.toNat % 2 ^ (m - 64) = y / 2 ^ 64] := by
        rw [prEvent_bind _ _ Measurable.of_discrete, prEvent_bind _ _ Measurable.of_discrete]
        congr 1; funext r0; exact prEvent_congr _ _ _ (fun r1 => hiff r0 r1)
      rw [hstep, hindep, prEvent_bv64_mod_two_pow (le_refl 64),
          prEvent_bv64_mod_two_pow (show m - 64 ≤ 64 by omega)]
      have hy0 : y % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)
      have hy1 : y / 2 ^ 64 < 2 ^ (m - 64) := by
        have hmEq : 2 ^ m = 2 ^ 64 * 2 ^ (m - 64) := by
          rw [← Nat.pow_add, show 64 + (m - 64) = m by omega]
        rw [hmEq] at hy; exact Nat.div_lt_of_lt_mul hy
      simp only [hy0, hy1, ↓reduceIte]
      rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
          ← Nat.cast_mul, ← Nat.pow_add, show 64 + (m - 64) = m by omega]
  · simp only [hy, ↓reduceIte]
    rw [prEvent_bind _ _ Measurable.of_discrete]
    trans ∫⁻ _ : BitVec 64, (0 : ℝ≥0∞) ∂𝒟[$ᵗ BitVec 64]
    · refine lintegral_congr fun r0 => ?_
      rw [prEvent_eq_zero_of_forall_mem_support]
      intro r1 _ hEq
      have hlt : flagPairAlpha m (r0, r1) < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
      omega
    · exact lintegral_zero

/-- Exact `n`-cycle joint uniformity of `drawFlagPairs n` projected via `flagPairAlpha m` (`m ≤ 128`). -/
theorem prEvent_drawFlagPairs_alphas_eq {m : Nat} (hm : m ≤ 128) :
    ∀ n (ys : List Nat), ys.length = n → (∀ y ∈ ys, y < 2 ^ m) →
      Pr{let ps ← drawFlagPairs n}[ps.map (flagPairAlpha m) = ys] =
        (((2 ^ m : Nat) : ℝ≥0∞)⁻¹) ^ n := by
  intro n; induction n with
  | zero =>
    intro ys hlen _
    have hnil : ys = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil; unfold drawFlagPairs; rw [prEvent_pure, pow_zero]; simp only [List.map_nil, ↓reduceIte]
  | succ n ih =>
    intro ys hlen hall
    cases ys with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons y rest =>
      have hy : y < 2 ^ m := hall y List.mem_cons_self
      have hrest : ∀ z ∈ rest, z < 2 ^ m := fun z hz => hall z (List.mem_cons_of_mem _ hz)
      have hlen' : rest.length = n := by simp only [List.length_cons] at hlen; omega
      let _ : MeasurableSpace (BitVec 64) := ⊤
      let _ : MeasurableSpace (List (BitVec 64 × BitVec 64)) := ⊤
      have : DiscreteMeasurableSpace (BitVec 64) := ⟨fun _ => trivial⟩
      have : DiscreteMeasurableSpace (List (BitVec 64 × BitVec 64)) := ⟨fun _ => trivial⟩
      unfold drawFlagPairs
      rw [prEvent_bind_eq_lintegral_of_discrete]
      trans ∫⁻ r0 : BitVec 64,
          (∫⁻ r1 : BitVec 64,
            (if flagPairAlpha m (r0, r1) = y then (((2 ^ m : Nat) : ℝ≥0∞)⁻¹) ^ n else 0)
            ∂𝒟[$ᵗ BitVec 64])
          ∂𝒟[$ᵗ BitVec 64]
      · refine lintegral_congr fun r0 => ?_
        rw [prEvent_bind_eq_lintegral_of_discrete]
        refine lintegral_congr fun r1 => ?_
        rw [prEvent_bind_eq_lintegral_of_discrete]
        by_cases h1 : flagPairAlpha m (r0, r1) = y
        · simp only [h1, ↓reduceIte]
          have hcon : (fun ps : List (BitVec 64 × BitVec 64) =>
              Pr{let z ← (pure ((r0, r1) :: ps) : ProbComp _)}[z.map (flagPairAlpha m) = y :: rest]) =
              (fun ps => if ps.map (flagPairAlpha m) = rest then (1 : ℝ≥0∞) else 0) := by
            funext ps; rw [prEvent_pure]
            simp only [List.map_cons, List.cons.injEq, h1, true_and]
          rw [hcon]
          trans Pr{let ps ← drawFlagPairs n}[ps.map (flagPairAlpha m) = rest]
          · rw [prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
            exact lintegral_congr fun ps => by by_cases h : ps.map (flagPairAlpha m) = rest <;> simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, Pi.one_apply]
          · exact ih rest hlen' hrest
        · simp only [h1, ↓reduceIte]
          trans ∫⁻ _ : List (BitVec 64 × BitVec 64), (0 : ℝ≥0∞) ∂𝒟[drawFlagPairs n]
          · refine lintegral_congr fun ps => ?_
            rw [prEvent_pure]; simp only [List.map_cons, List.cons.injEq, h1, false_and, ↓reduceIte]
          · exact lintegral_zero
      · have hpair := prEvent_drawFlagPair_alpha_eq hm y
        simp only [hy, ↓reduceIte] at hpair
        have heq_p : (∫⁻ r0 : BitVec 64,
            (∫⁻ r1 : BitVec 64,
              (if flagPairAlpha m (r0, r1) = y then (((2 ^ m : Nat) : ℝ≥0∞)⁻¹) ^ n else 0)
              ∂𝒟[$ᵗ BitVec 64])
            ∂𝒟[$ᵗ BitVec 64]) =
            Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
               let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[flagPairAlpha m (r0, r1) = y] *
              (((2 ^ m : Nat) : ℝ≥0∞)⁻¹) ^ n := by
          rw [prEvent_bind _ _ Measurable.of_discrete, ← lintegral_mul_const _ Measurable.of_discrete]
          refine lintegral_congr fun r0 => ?_
          rw [prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete,
              ← lintegral_mul_const _ Measurable.of_discrete]
          refine lintegral_congr fun r1 => ?_
          by_cases h : flagPairAlpha m (r0, r1) = y <;>
            simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, Pi.one_apply, one_mul, zero_mul]
        rw [heq_p, hpair, pow_succ']

/-- Exact length invariant of `drawFlagPairs`. -/
theorem mem_support_drawFlagPairs_length {n : Nat} {ps : List (BitVec 64 × BitVec 64)}
    (hps : ps ∈ support (drawFlagPairs n)) : ps.length = n := by
  induction n generalizing ps with
  | zero => unfold drawFlagPairs at hps; simp only [support_pure, Set.mem_singleton_iff] at hps; subst hps; rfl
  | succ n ih =>
    unfold drawFlagPairs at hps
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hps
    rcases hps with ⟨_, _, _, _, rest, hrest, rfl⟩
    rw [List.length_cons, ih hrest]

/-- Exact union bound on ANY cycle multiplier `α_c = 0`: `≤ n / 2^m`. -/
theorem prEvent_drawFlagPairs_zero_le {m : Nat} (hm : m ≤ 128) :
    ∀ n, Pr{let ps ← drawFlagPairs n}[∃ c, c < n ∧ (ps.map (flagPairAlpha m)).getD c 0 = 0] ≤
      (n : ℝ≥0∞) * ((2 ^ m : Nat) : ℝ≥0∞)⁻¹ := by
  intro n; induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, prEvent_eq_zero_of_forall_mem_support]
    intro _ _ ⟨_, hc, _⟩; exact absurd hc (Nat.not_lt_zero _)
  | succ n ih =>
    let _ : MeasurableSpace (BitVec 64) := ⊤
    let _ : MeasurableSpace (List (BitVec 64 × BitVec 64)) := ⊤
    have : DiscreteMeasurableSpace (BitVec 64) := ⟨fun _ => trivial⟩
    have : DiscreteMeasurableSpace (List (BitVec 64 × BitVec 64)) := ⟨fun _ => trivial⟩
    unfold drawFlagPairs
    rw [prEvent_bind_eq_lintegral_of_discrete]
    have hstep : ∀ r0 r1 : BitVec 64,
        Pr{let ps ← (do let rest ← drawFlagPairs n; pure ((r0, r1) :: rest) : ProbComp (List (BitVec 64 × BitVec 64)))}[
          ∃ c, c < n + 1 ∧ (ps.map (flagPairAlpha m)).getD c 0 = 0] ≤
        (if flagPairAlpha m (r0, r1) = 0 then (1 : ℝ≥0∞) else 0) +
          Pr{let rest ← drawFlagPairs n}[∃ c, c < n ∧ (rest.map (flagPairAlpha m)).getD c 0 = 0] := fun r0 r1 => by
      by_cases h0 : flagPairAlpha m (r0, r1) = 0
      · simp only [h0, ↓reduceIte]
        refine le_trans ?_ le_self_add
        rw [prEvent_eq_evalDist_of_discrete]; exact MeasureTheory.prob_le_one
      · simp only [h0, ↓reduceIte, zero_add]
        rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
            ← lintegral_indicator_one MeasurableSet.of_discrete]
        refine lintegral_mono fun rest => ?_
        rw [prEvent_pure]
        have hiff : (∃ c, c < n + 1 ∧ (((r0, r1) :: rest).map (flagPairAlpha m)).getD c 0 = 0) ↔
            (∃ c, c < n ∧ (rest.map (flagPairAlpha m)).getD c 0 = 0) := by
          constructor
          · rintro ⟨c, hc, hzc⟩
            cases c with
            | zero => simp only [List.map_cons, List.getD_cons_zero] at hzc; exact absurd hzc h0
            | succ c' => exact ⟨c', by omega, by simpa only [List.map_cons, List.getD_cons_succ] using hzc⟩
          · rintro ⟨c', hc', hzc'⟩
            exact ⟨c' + 1, by omega, by simpa only [List.map_cons, List.getD_cons_succ] using hzc'⟩
        by_cases h : ∃ c, c < n ∧ (rest.map (flagPairAlpha m)).getD c 0 = 0
        · simp only [hiff.mpr h, h, Set.indicator, Set.mem_ofPred_eq, ↓reduceIte, Pi.one_apply, le_refl]
        · simp only [show ¬(∃ c, c < n + 1 ∧ (((r0, r1) :: rest).map (flagPairAlpha m)).getD c 0 = 0) from fun h' => h (hiff.mp h'),
            h, Set.indicator, Set.mem_ofPred_eq, ↓reduceIte, le_refl]
    calc _ ≤ ∫⁻ r0 : BitVec 64, (∫⁻ r1 : BitVec 64,
            ((if flagPairAlpha m (r0, r1) = 0 then (1 : ℝ≥0∞) else 0) +
              Pr{let rest ← drawFlagPairs n}[∃ c, c < n ∧ (rest.map (flagPairAlpha m)).getD c 0 = 0])
            ∂𝒟[$ᵗ BitVec 64]) ∂𝒟[$ᵗ BitVec 64] :=
          lintegral_mono fun r0 => by
            rw [prEvent_bind_eq_lintegral_of_discrete]
            exact lintegral_mono fun r1 => hstep r0 r1
      _ = Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
             let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[flagPairAlpha m (r0, r1) = 0] +
            Pr{let rest ← drawFlagPairs n}[∃ c, c < n ∧ (rest.map (flagPairAlpha m)).getD c 0 = 0] := by
          have hconst : ∀ r0 : BitVec 64,
              (∫⁻ r1 : BitVec 64,
                ((if flagPairAlpha m (r0, r1) = 0 then (1 : ℝ≥0∞) else 0) +
                  Pr{let rest ← drawFlagPairs n}[∃ c, c < n ∧ (rest.map (flagPairAlpha m)).getD c 0 = 0])
                ∂𝒟[$ᵗ BitVec 64]) =
              Pr{let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[flagPairAlpha m (r0, r1) = 0] +
              Pr{let rest ← drawFlagPairs n}[∃ c, c < n ∧ (rest.map (flagPairAlpha m)).getD c 0 = 0] := fun r0 => by
            have hrew : (∫⁻ r1 : BitVec 64, (if flagPairAlpha m (r0, r1) = 0 then (1 : ℝ≥0∞) else 0) ∂𝒟[$ᵗ BitVec 64]) =
                Pr{let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[flagPairAlpha m (r0, r1) = 0] := by
              rw [prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
              exact lintegral_congr fun r1 => by
                by_cases h : flagPairAlpha m (r0, r1) = 0
                · have hm' : r1 ∈ ({r1 : BitVec 64 | flagPairAlpha m (r0, r1) = 0} : Set (BitVec 64)) := h
                  simp only [h, ↓reduceIte, Set.indicator_of_mem hm', Pi.one_apply]
                · have hnm' : r1 ∉ ({r1 : BitVec 64 | flagPairAlpha m (r0, r1) = 0} : Set (BitVec 64)) := h
                  simp only [h, ↓reduceIte, Set.indicator_of_notMem hnm']
            rw [lintegral_add_right _ measurable_const, lintegral_const,
                show 𝒟[($ᵗ BitVec 64 : ProbComp (BitVec 64))] Set.univ = 1 from MeasureTheory.measure_univ,
                mul_one, hrew]
          simp_rw [hconst]
          rw [lintegral_add_right _ measurable_const, lintegral_const,
              show 𝒟[($ᵗ BitVec 64 : ProbComp (BitVec 64))] Set.univ = 1 from MeasureTheory.measure_univ,
              mul_one, prEvent_bind _ _ Measurable.of_discrete]
      _ ≤ ((2 ^ m : Nat) : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞) * ((2 ^ m : Nat) : ℝ≥0∞)⁻¹ := by
          refine add_le_add ?_ ih
          have hp := prEvent_drawFlagPair_alpha_eq hm 0
          simp only [Nat.two_pow_pos m, ↓reduceIte] at hp; rw [hp]
      _ = ((n + 1 : Nat) : ℝ≥0∞) * ((2 ^ m : Nat) : ℝ≥0∞)⁻¹ := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; exact add_comm _ _

-- =====================================================================
-- Section 2: `FuelShiftInv` & `PaddedTickDom` Combinators + Outer Models
-- =====================================================================

/-- Mapping the non-tick component preserves `FuelShiftInv`. -/
theorem fuelShiftInv_map_fst {α β : Type} {c : Nat → ProbComp (α × Nat)} {M : Nat} (f : α → β)
    (h : FuelShiftInv c M) :
    FuelShiftInv (fun q => (fun r => (f r.1, r.2)) <$> c q) M := by
  refine ⟨fun q r hr => ?_, fun B q1 q2 hq1 hq2 g => ?_⟩
  · rw [support_map] at hr; rcases hr with ⟨r0, hr0, rfl⟩; exact h.q_le q r0 hr0
  · let _ : MeasurableSpace (α × Nat) := ⊤; let _ : MeasurableSpace (β × Nat) := ⊤
    have : DiscreteMeasurableSpace (α × Nat) := ⟨fun _ => trivial⟩
    have : DiscreteMeasurableSpace (β × Nat) := ⟨fun _ => trivial⟩
    have hrew : ∀ q, fuelLintegral (fun qt => (fun r => (f r.1, r.2)) <$> c qt) q B g =
        fuelLintegral c q B (fun a t => g (f a) t) := fun q => by
      dsimp only [fuelLintegral]
      rw [map_eq_bind_pure_comp, evalDist_bind_of_discrete,
          Measure.lintegral_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      refine lintegral_congr fun r => ?_
      change (∫⁻ r2 : β × Nat, _ ∂𝒟[pure (f r.1, r.2)]) = _
      rw [evalDist_pure, lintegral_dirac' _ Measurable.of_discrete]
    rw [hrew q1, hrew q2]; exact h.shift B q1 q2 hq1 hq2 _

/-- Mapping the non-tick component preserves `PaddedTickDom` (to zero residual). -/
private theorem paddedTickDom_map_fst0 {ν : DiscDist} {α β : Type} {c : ProbComp (α × Nat)}
    {q N : Nat} {rem : α → Nat} (f : α → β) (h : PaddedTickDom ν c q rem N) :
    PaddedTickDom ν ((fun r => (f r.1, r.2)) <$> c) q (fun _ => 0) N := by
  rw [map_eq_bind_pure_comp]
  refine paddedTickDom_bind (c2 := fun a q' => pure (f a, q')) h fun r _ => ?_
  exact paddedTickDom_mono (paddedTickDom_pure ν (f r.1) r.2 (fun _ => 0)) (fun _ => le_rfl) (Nat.zero_le _)

/-- Constant-`d` bind rule for `PaddedTickDom`. -/
private theorem paddedTickDom_bind_const' {ν : DiscDist} {α β : Type}
    {d : ProbComp α} {c : α → ProbComp (β × Nat)} {q N : Nat} {rem : β → Nat}
    (hc : ∀ a ∈ support d, PaddedTickDom ν (c a) q rem N) :
    PaddedTickDom ν (do let a ← d; c a) q rem N := by
  refine ⟨fun r hr => ?_, fun B => ?_⟩
  · simp only [support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨a, ha, hr⟩; exact (hc a ha).1 r hr
  · let _ : MeasurableSpace α := ⊤; let _ : MeasurableSpace (β × Nat) := ⊤
    have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
    have : DiscreteMeasurableSpace (β × Nat) := ⟨fun _ => trivial⟩
    unfold paddedTailIntegral
    rw [evalDist_bind_of_discrete, Measure.lintegral_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    calc _ ≤ ∫⁻ _ : α, ENNReal.ofReal ((DiscDist.iidSum N ν).tail B) ∂𝒟[d] :=
          lintegral_mono_ae (evalDist.ae_of_forall_mem_support d _ MeasurableSet.of_discrete fun a ha => (hc a ha).2 B)
      _ = ENNReal.ofReal ((DiscDist.iidSum N ν).tail B) := by
          rw [lintegral_const, show 𝒟[d] Set.univ = 1 from MeasureTheory.measure_univ, mul_one]

/-- Exact hypothesis predicate ensuring every `.ready` branch of `C.step1Outcome` yields a valid
`TowerConfig` and dominating Klein parameters (`KleinParamDomOk`). -/
def ContractTowerValid {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis) (m detSqFp32 : Nat) : Prop :=
  40 ≤ m ∧ m ≤ k ∧ k ≤ 65 ∧
  (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 % 8 = 0 ∧
  (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + REGION_C_OFF + arenaTotalBytes m < 2 ^ 64 ∧
  ∀ (isHeavy : Bool) (pIdx s0Fp32 : Nat) (xs : List Nat)
    (M_b : Fin m → Fin m → Int) (D_b : Fin m → Nat) (dShift : Nat)
    (M_k : Nat → Nat → Int) (P_k : Nat → KleinCoordParam) (isShort : (Fin m → Int) → Bool),
    pIdx < 144 →
    (isHeavy = false → pIdx < 18) →
    (dimParams m).s0LightFp32 ≤ s0Fp32 → s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28 →
    C.step1Outcome m isHeavy pIdx s0Fp32 xs = .ready M_b D_b dShift M_k P_k isShort →
    (∀ j, j < m → KleinParamDomOk (P_k j)) ∧
    (∀ r j : Fin m, r < j → -(2 ^ 63 : Int) ≤ M_b j r ∧ M_b j r < 2 ^ 63) ∧
    (2 ^ 32 ≤ detSqFp32 → detSqFp32 < 2 ^ 105 →
      ∀ l, 1 ≤ l → l ≤ towerLevels isHeavy →
        let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
        let sp := Nat.log2 e.val - 3
        let pFp32 := (e.val * 2 ^ 32) / 2 ^ sp
        let sTopSq := computeSTopSqModel pFp32 s0Fp32 detSqFp32
        let d := towerLevelDesc m isHeavy l
        let csSq := levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift
        wordsPerVec (initParams M_b D_b csSq).B ≤ towerSlotWords isHeavy)

/-- Helper: build `TowerConfig.Valid` for a `.ready` branch with nonzero `alphas`. -/
theorem ready_cfg_valid {p k m pIdx s0Fp32 detSqFp32 n1Out n1In : Nat}
    {image : Image} {B : TrialLoopBases} {basis : Basis k} {isHeavy : Bool}
    {C : Step0Step1Contract p k image B basis} {xs : List Nat}
    {M_b : Fin m → Fin m → Int} {D_b : Fin m → Nat} {dShift : Nat}
    {M_k : Nat → Nat → Int} {P_k : Nat → KleinCoordParam} {isShort : (Fin m → Int) → Bool}
    {ps : List (BitVec 64 × BitVec 64)}
    (hCV : ContractTowerValid C m detSqFp32)
    (hpIdx : pIdx < 144) (hpMode : isHeavy = false → pIdx < 18)
    (hs0Lo : (dimParams m).s0LightFp32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (hn1Out : n1Out < 2 ^ 63) (hn1In : n1In < 2 ^ 63)
    (hOut : C.step1Outcome m isHeavy pIdx s0Fp32 xs = .ready M_b D_b dShift M_k P_k isShort)
    (hpsLen : ps.length = if isHeavy then 3 else 2)
    (hNz : ∀ c, c < (if isHeavy then 3 else 2) → (ps.map (flagPairAlpha m)).getD c 0 ≠ 0) :
    let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
    let sp := Nat.log2 e.val - 3
    let pFp32 := (e.val * 2 ^ 32) / 2 ^ sp
    let sTopSq := computeSTopSqModel pFp32 s0Fp32 detSqFp32
    let sb := (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
    let alphas : Fin 3 → Nat := fun c => (ps.map (flagPairAlpha m)).getD c.val 0
    let babai : Nat → Babai2MParams m := fun l =>
      let d := towerLevelDesc m isHeavy l
      initParams M_b D_b (levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift)
    (mkTowerConfig m k isHeavy sb n1Out n1In alphas babai M_k P_k).Valid sb := by
  intro e sp pFp32 sTopSq sb alphas babai
  obtain ⟨hm40, hmk, hk65, hsbAl, hArenaEnd, hReady⟩ := hCV
  obtain ⟨_, hMb, hW⟩ := hReady isHeavy pIdx s0Fp32 xs M_b D_b dShift M_k P_k isShort hpIdx hpMode hs0Lo hs0Hi hOut
  refine mkTowerConfig_valid hm40 hmk hk65 hsbAl hArenaEnd hn1Out hn1In ?_ ?_ ?_
  · intro c hc
    refine ⟨Nat.pos_of_ne_zero (hNz c.val hc), ?_⟩
    have hc_lt : c.val < (ps.map (flagPairAlpha m)).length := by rw [List.length_map, hpsLen]; exact hc
    dsimp only [alphas]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc_lt, Option.getD_some, List.getElem_map]
    exact Nat.mod_lt _ (Nat.two_pow_pos m)
  · exact hW hdetLo hdetHi
  · intro l _ _ j r hrj
    dsimp only [babai, initParams]
    exact hMb r j hrj

/-- Every `oneTrialModel` outcome has code `0` or `1`. -/
theorem oneTrialModel_code_01 {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (m : Nat) (hm1 : 1 ≤ m) (isHeavy : Bool) (pIdx s0Fp32 detSqFp32 n1Out n1In : Nat) :
    ∀ q r, r ∈ support (oneTrialModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In q) →
      r.1 = 0 ∨ r.1 = 1 := by
  intro q r hr
  unfold oneTrialModel at hr
  simp only [support_bind, Set.mem_iUnion] at hr
  rcases hr with ⟨oxs, _, hr⟩
  cases oxs with
  | none => simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Or.inl rfl
  | some xs =>
    dsimp only at hr
    by_cases hnz : ∃ x ∈ xs, x ≠ 0
    · rw [ite_eq_left hnz] at hr
      cases hO : C.step1Outcome m isHeavy pIdx s0Fp32 xs with
      | hit => rw [hO] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Or.inr rfl
      | abort => rw [hO] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Or.inl rfl
      | ready M_b D_b dShift M_k P_k isShort =>
        rw [hO] at hr; simp only [support_bind, Set.mem_iUnion] at hr
        rcases hr with ⟨ps, _, hr⟩
        by_cases hNz : ∀ c, c < (if isHeavy then 3 else 2) →
            (ps.map fun pr => (pr.1.toNat + pr.2.toNat * 2 ^ 64) % 2 ^ m).getD c 0 ≠ 0
        · rw [ite_eq_left hNz] at hr
          simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
          rcases hr with ⟨rt, _, rfl⟩
          split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
        · rw [ite_eq_right hNz, support_pure, Set.mem_singleton_iff] at hr; rw [hr]; exact Or.inl rfl
    · rw [ite_eq_right hnz, support_pure, Set.mem_singleton_iff] at hr; rw [hr]; exact Or.inl rfl

/-- Every `runTrialsModel` outcome has code `0` or `1`. -/
theorem runTrialsModel_code_01 {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (m : Nat) (hm1 : 1 ≤ m) (isHeavy : Bool) (pIdx s0Fp32 detSqFp32 n1Out n1In : Nat) :
    ∀ rem q r, r ∈ support (runTrialsModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In rem q) →
      r.1 = 0 ∨ r.1 = 1 := by
  intro rem; induction rem with
  | zero => intro q r hr; unfold runTrialsModel at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Or.inl rfl
  | succ rem ih =>
    intro q r hr; unfold runTrialsModel at hr
    simp only [support_bind, Set.mem_iUnion] at hr
    rcases hr with ⟨r1, hr1, hr⟩
    split_ifs at hr with h0
    · exact ih r1.2 r hr
    · simp only [support_pure, Set.mem_singleton_iff] at hr; rw [hr]
      exact oneTrialModel_code_01 C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In q r1 hr1

private theorem fuelShiftInv_ite_const {α : Type} {P : Prop} [Decidable P]
    {f g : Nat → ProbComp (α × Nat)} {M : Nat}
    (ht : P → FuelShiftInv f M) (hf : ¬P → FuelShiftInv g M) :
    FuelShiftInv (fun q => if P then f q else g q) M := by
  by_cases h : P
  · convert ht h using 1; funext q; exact ite_eq_left h
  · convert hf h using 1; funext q; exact ite_eq_right h

private theorem paddedTickDom_ite_const {α : Type} {P : Prop} [Decidable P]
    {c1 c2 : ProbComp (α × Nat)} {q : Nat} {rem : α → Nat} {N : Nat}
    (ht : P → PaddedTickDom klein1DCondDomDist c1 q rem N)
    (hf : ¬P → PaddedTickDom klein1DCondDomDist c2 q rem N) :
    PaddedTickDom klein1DCondDomDist (if P then c1 else c2) q rem N := by
  by_cases h : P
  · rw [ite_eq_left h]; exact ht h
  · rw [ite_eq_right h]; exact hf h

/-- Exact `FuelShiftInv 5` for `oneTrialModel`! -/
theorem oneTrialModel_fuelShiftInv {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    {m pIdx s0Fp32 detSqFp32 n1Out n1In : Nat} (hm1 : 1 ≤ m) (isHeavy : Bool)
    (hCV : ContractTowerValid C m detSqFp32) (hpIdx : pIdx < 144) (hpMode : isHeavy = false → pIdx < 18)
    (hs0Lo : (dimParams m).s0LightFp32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (hn1Out : n1Out < 2 ^ 63) (hn1In : n1In < 2 ^ 63) :
    FuelShiftInv (oneTrialModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In) 5 := by
  unfold oneTrialModel
  refine fuelShiftInv_bind_const fun oxs _ => ?_
  cases oxs with
  | none => exact fuelShiftInv_pure 0 5
  | some xs =>
    by_cases hnz : ∃ x ∈ xs, x ≠ 0
    · simp only [hnz, ↓reduceIte]
      cases hO : C.step1Outcome m isHeavy pIdx s0Fp32 xs with
      | hit => exact fuelShiftInv_pure 1 5
      | abort => exact fuelShiftInv_pure 0 5
      | ready M_b D_b dShift M_k P_k isShort =>
        refine fuelShiftInv_bind_const fun ps hps => ?_
        refine fuelShiftInv_ite_const (fun hNz => ?_) (fun _ => fuelShiftInv_pure 0 5)
        have hpsLen := mem_support_drawFlagPairs_length hps
        have hV := ready_cfg_valid hCV hpIdx hpMode hs0Lo hs0Hi hdetLo hdetHi hn1Out hn1In hO hpsLen hNz
        let cfg := mkTowerConfig m k isHeavy (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
          n1Out n1In (fun c => (ps.map (flagPairAlpha m)).getD c.val 0)
          (fun l => initParams M_b D_b (levelCsSqModel
            (computeSTopSqModel (((prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val * 2 ^ 32) / 2 ^ (Nat.log2 (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val - 3)) s0Fp32 detSqFp32)
            dShift (towerLevels isHeavy) (towerTopShift isHeavy) l (towerLevelDesc m isHeavy l).shift))
          M_k P_k
        have hfs := towerRunModel_fuelShiftInv (cfg := cfg) hV (show 1 ≤ cfg.m from hm1) isShort (TowerArenaState.empty m)
        have hmap := fuelShiftInv_map_fst (fun t : Nat × (Option (Fin m → Int) × TowerArenaState m) =>
          if t.1 = 1 then 1 else 0) hfs
        have hEq : (fun q => (do
            let r ← towerRunModel cfg (show 1 ≤ cfg.m from hm1) isShort (TowerArenaState.empty m) q
            pure (if r.1 = 1 then 1 else 0, r.2.2.2))) =
          (fun q => (fun r => (if r.1.1 = 1 then 1 else 0, r.2)) <$>
            reTick4 <$> towerRunModel cfg (show 1 ≤ cfg.m from hm1) isShort (TowerArenaState.empty m) q) := by
          funext q
          rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
          simp only [pure_bind, Function.comp_def, reTick4]
        exact hEq ▸ hmap
    · simp only [hnz, ↓reduceIte]; exact fuelShiftInv_pure 0 5

/-- Exact `PaddedTickDom` for `oneTrialModel` (`m * maxTowerRunKleinCalls m isHeavy n1Out n1In` draws)! -/
theorem oneTrialModel_paddedTickDom {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    {m pIdx s0Fp32 detSqFp32 n1Out n1In q : Nat} (hm1 : 1 ≤ m) (isHeavy : Bool)
    (hCV : ContractTowerValid C m detSqFp32) (hpIdx : pIdx < 144) (hpMode : isHeavy = false → pIdx < 18)
    (hs0Lo : (dimParams m).s0LightFp32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (hn1Out : n1Out < 2 ^ 63) (hn1In : n1In < 2 ^ 63) :
    PaddedTickDom klein1DCondDomDist
      (oneTrialModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In q) q
      (fun _ => 0) (m * maxTowerRunKleinCalls m isHeavy n1Out n1In) := by
  unfold oneTrialModel
  refine paddedTickDom_bind_const' fun oxs _ => ?_
  cases oxs with
  | none => exact paddedTickDom_mono (paddedTickDom_pure _ 0 q (fun _ => 0)) (fun _ => le_rfl) (Nat.zero_le _)
  | some xs =>
    by_cases hnz : ∃ x ∈ xs, x ≠ 0
    · simp only [hnz, ↓reduceIte]
      cases hO : C.step1Outcome m isHeavy pIdx s0Fp32 xs with
      | hit => exact paddedTickDom_mono (paddedTickDom_pure _ 1 q (fun _ => 0)) (fun _ => le_rfl) (Nat.zero_le _)
      | abort => exact paddedTickDom_mono (paddedTickDom_pure _ 0 q (fun _ => 0)) (fun _ => le_rfl) (Nat.zero_le _)
      | ready M_b D_b dShift M_k P_k isShort =>
        refine paddedTickDom_bind_const' fun ps hps => ?_
        refine paddedTickDom_ite_const (fun hNz => ?_) (fun _ =>
          paddedTickDom_mono (paddedTickDom_pure _ 0 q (fun _ => 0)) (fun _ => le_rfl) (Nat.zero_le _))
        have hpsLen := mem_support_drawFlagPairs_length hps
        have hV := ready_cfg_valid hCV hpIdx hpMode hs0Lo hs0Hi hdetLo hdetHi hn1Out hn1In hO hpsLen hNz
        have hpar := (hCV.2.2.2.2.2 isHeavy pIdx s0Fp32 xs M_b D_b dShift M_k P_k isShort hpIdx hpMode hs0Lo hs0Hi hO).1
        let cfg := mkTowerConfig m k isHeavy (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
          n1Out n1In (fun c => (ps.map (flagPairAlpha m)).getD c.val 0)
          (fun l => initParams M_b D_b (levelCsSqModel
            (computeSTopSqModel (((prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val * 2 ^ 32) / 2 ^ (Nat.log2 (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val - 3)) s0Fp32 detSqFp32)
            dShift (towerLevels isHeavy) (towerTopShift isHeavy) l (towerLevelDesc m isHeavy l).shift))
          M_k P_k
        have hdom := towerRunModel_paddedTickDom (cfg := cfg) hV (show 1 ≤ cfg.m from hm1) hpar isShort q
        have hcalls := towerRunMaxKleinCalls_eq_max (cfg := cfg) rfl rfl rfl rfl rfl (fun _ _ => rfl)
        rw [hcalls] at hdom
        have hmap := paddedTickDom_map_fst0 (fun t : Nat × (Option (Fin m → Int) × TowerArenaState m) =>
          if t.1 = 1 then 1 else 0) hdom
        have hEq : (do
            let r ← towerRunModel cfg (show 1 ≤ cfg.m from hm1) isShort (TowerArenaState.empty m) q
            pure (if r.1 = 1 then 1 else 0, r.2.2.2)) =
          ((fun r => (if r.1.1 = 1 then 1 else 0, r.2)) <$>
            reTick4 <$> towerRunModel cfg (show 1 ≤ cfg.m from hm1) isShort (TowerArenaState.empty m) q) := by
          rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
          simp only [pure_bind, Function.comp_def, reTick4]
        exact hEq ▸ hmap
    · simp only [hnz, ↓reduceIte]
      exact paddedTickDom_mono (paddedTickDom_pure _ 0 q (fun _ => 0)) (fun _ => le_rfl) (Nat.zero_le _)

/-- Exact equality `runTrialsModel = iterTrials (oneTrialModel)`. -/
theorem runTrialsModel_eq_iterTrials {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (m : Nat) (hm1 : 1 ≤ m) (isHeavy : Bool) (pIdx s0Fp32 detSqFp32 n1Out n1In : Nat) :
    ∀ rem q, runTrialsModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In rem q =
      iterTrials (oneTrialModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In) rem q := by
  intro rem; induction rem with
  | zero => intro q; rfl
  | succ rem ih =>
    intro q; unfold runTrialsModel iterTrials; congr 1; funext r; split_ifs; · exact ih r.2
    · rfl

/-- Exact `PaddedTickDom` for `runTrialsModel` (`rem * (m * maxTowerRunKleinCalls)` draws). -/
theorem runTrialsModel_paddedTickDom {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    {m pIdx s0Fp32 detSqFp32 n1Out n1In : Nat} (hm1 : 1 ≤ m) (isHeavy : Bool)
    (hCV : ContractTowerValid C m detSqFp32) (hpIdx : pIdx < 144) (hpMode : isHeavy = false → pIdx < 18)
    (hs0Lo : (dimParams m).s0LightFp32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (hn1Out : n1Out < 2 ^ 63) (hn1In : n1In < 2 ^ 63) :
    ∀ rem q, PaddedTickDom klein1DCondDomDist
      (runTrialsModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In rem q) q
      (fun _ => 0) (rem * (m * maxTowerRunKleinCalls m isHeavy n1Out n1In)) := by
  intro rem; induction rem with
  | zero => intro q; unfold runTrialsModel; rw [Nat.zero_mul]; exact paddedTickDom_pure _ 0 q (fun _ => 0)
  | succ rem ih =>
    intro q; unfold runTrialsModel
    have h1 := paddedTickDom_add_const
      (oneTrialModel_paddedTickDom C hm1 isHeavy hCV hpIdx hpMode hs0Lo hs0Hi hdetLo hdetHi hn1Out hn1In (q := q))
      (rem * (m * maxTowerRunKleinCalls m isHeavy n1Out n1In))
    rw [show m * maxTowerRunKleinCalls m isHeavy n1Out n1In + rem * (m * maxTowerRunKleinCalls m isHeavy n1Out n1In) =
          (rem + 1) * (m * maxTowerRunKleinCalls m isHeavy n1Out n1In) by ring] at h1
    refine paddedTickDom_bind (c2 := fun a q' =>
        if a = 0 then runTrialsModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In rem q' else pure (a, q')) h1 fun r _ => ?_
    rw [Nat.zero_add]; split_ifs
    · exact ih r.2
    · exact paddedTickDom_mono (paddedTickDom_pure _ r.1 r.2 (fun _ => 0)) (fun _ => le_rfl) (Nat.zero_le _)

/-- Single-trial Chebyshev overflow bound `≤ ENNReal.ofReal (3 / 10^12)` whenever `10^14 ≤ m * N_one`. -/
theorem oneTrialModel_ov_le {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    {m pIdx s0Fp32 detSqFp32 n1Out n1In : Nat} (hm1 : 1 ≤ m) (isHeavy : Bool)
    (hCV : ContractTowerValid C m detSqFp32) (hpIdx : pIdx < 144) (hpMode : isHeavy = false → pIdx < 18)
    (hs0Lo : (dimParams m).s0LightFp32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (hn1Out : n1Out < 2 ^ 63) (hn1In : n1In < 2 ^ 63)
    (hN : 10 ^ 14 ≤ m * maxTowerRunKleinCalls m isHeavy n1Out n1In) (q : Nat) :
    Pr{let r ← oneTrialModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In q}[
      chebTickBudget (m * maxTowerRunKleinCalls m isHeavy n1Out n1In) < q - r.2] ≤
      ENNReal.ofReal (3 / 10 ^ 12) := by
  have hdom := oneTrialModel_paddedTickDom C hm1 isHeavy hCV hpIdx hpMode hs0Lo hs0Hi hdetLo hdetHi hn1Out hn1In (q := q)
  have hN1 : 1 ≤ m * maxTowerRunKleinCalls m isHeavy n1Out n1In := le_trans (by decide) hN
  exact (prEvent_ticks_gt_chebyshev_cap hN1 (chebTickBudget_ge_real _) hdom).trans
    (ENNReal.ofReal_le_ofReal (cheb_cap_lt_3e_12 hN))

-- =====================================================================
-- Section 3: Exact Phase-Level Bounds & Outer-Sweep Reduction
-- =====================================================================

/-- Exact `FuelShiftInv 5` for `runTrialsModel`. -/
theorem runTrialsModel_fuelShiftInv {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    {m pIdx s0Fp32 detSqFp32 n1Out n1In : Nat} (hm1 : 1 ≤ m) (isHeavy : Bool)
    (hCV : ContractTowerValid C m detSqFp32) (hpIdx : pIdx < 144) (hpMode : isHeavy = false → pIdx < 18)
    (hs0Lo : (dimParams m).s0LightFp32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (hn1Out : n1Out < 2 ^ 63) (hn1In : n1In < 2 ^ 63) :
    ∀ rem, FuelShiftInv (runTrialsModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In rem) 5 := by
  intro rem; induction rem with
  | zero => exact fuelShiftInv_pure 0 5
  | succ rem ih =>
    change FuelShiftInv (fun q => do
      let r ← oneTrialModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In q
      if r.1 = 0 then runTrialsModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In rem r.2 else pure r) 5
    refine fuelShiftInv_bind
      (c2 := fun a q => if a = 0 then runTrialsModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 n1Out n1In rem q else pure (a, q))
      (oneTrialModel_fuelShiftInv C hm1 isHeavy hCV hpIdx hpMode hs0Lo hs0Hi hdetLo hdetHi hn1Out hn1In)
      fun a => ?_
    split_ifs; · exact ih
    · exact fuelShiftInv_pure a 5

/-- Kernel-certified `n1Out, n1In < 2^63` and `10^14 ≤ m * N_one` across ALL phases and dims `40 ≤ m ≤ 65`. -/
theorem phaseN1_bounds {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65) :
    let dp := dimParams m
    (dp.isTwoScale = true →
      ∀ i, 7 ≤ i → i < dp.nScaleAPrimes →
        (phaseN1Schedule m false true i).1 < 2 ^ 63 ∧
        (phaseN1Schedule m false true i).2 < 2 ^ 63 ∧
        10 ^ 14 ≤ m * maxTowerRunKleinCalls m false (phaseN1Schedule m false true i).1 (phaseN1Schedule m false true i).2) ∧
    (∀ i < dp.nLightPrimes,
      (phaseN1Schedule m false false i).1 < 2 ^ 63 ∧
      (phaseN1Schedule m false false i).2 < 2 ^ 63 ∧
      10 ^ 14 ≤ m * maxTowerRunKleinCalls m false (phaseN1Schedule m false false i).1 (phaseN1Schedule m false false i).2) ∧
    (∀ i < dp.jMax, dp.nLightPrimes ≤ i →
      (phaseN1Schedule m true false i).1 < 2 ^ 63 ∧
      (phaseN1Schedule m true false i).2 < 2 ^ 63 ∧
      10 ^ 14 ≤ m * maxTowerRunKleinCalls m true (phaseN1Schedule m true false i).1 (phaseN1Schedule m true false i).2) := by
  have h14 := singleTrialKleinCalls_ge_1e14 ⟨m - 40, by omega⟩
  have hlt : ∀ mIdx : Fin 26,
      let mm := 40 + mIdx.val
      let d := dimParams mm
      (d.isTwoScale = true → ∀ j ∈ List.range (d.nScaleAPrimes - 7), scaleAN1Div1024 mm (7 + j) < 2 ^ 63) ∧
      (∀ i ∈ List.range d.nLightPrimes, lightN1Div1024 mm i < 2 ^ 63) ∧
      d.n1Heavy < 2 ^ 63 := by decide
  have hb := hlt ⟨m - 40, by omega⟩
  simp only [show 40 + (m - 40) = m by omega] at h14 hb
  refine ⟨fun h2s i hi7 hi => ?_, fun i hi => ?_, fun i _ _ => ?_⟩
  · unfold phaseN1Schedule; simp only [Bool.false_eq_true, ↓reduceIte]
    have hmem : i - 7 ∈ List.range ((dimParams m).nScaleAPrimes - 7) := List.mem_range.mpr (by omega)
    have h1 := hb.1 h2s (i - 7) hmem
    have h2 := h14.1 h2s (i - 7) hmem
    rw [show 7 + (i - 7) = i by omega] at h1 h2
    exact ⟨by decide, h1, h2⟩
  · unfold phaseN1Schedule; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by decide, hb.2.1 i (List.mem_range.mpr hi), h14.2.1 i (List.mem_range.mpr hi)⟩
  · unfold phaseN1Schedule; simp only [↓reduceIte]
    exact ⟨by decide, hb.2.2, h14.2.2⟩

/-- Exact `FuelShiftInv 5` for `runPhaseModel`. -/
theorem runPhaseModel_fuelShiftInv {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    {m s0Fp32 detSqFp32 : Nat} (hm1 : 1 ≤ m) (isHeavy isScaleA : Bool)
    (hCV : ContractTowerValid C m detSqFp32)
    (hs0Lo : (dimParams m).s0LightFp32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105) :
    ∀ pStart cnt,
      pStart + cnt ≤ 144 →
      (isHeavy = false → pStart + cnt ≤ 18) →
      (∀ i, pStart ≤ i → i < pStart + cnt →
        (phaseN1Schedule m isHeavy isScaleA i).1 < 2 ^ 63 ∧
        (phaseN1Schedule m isHeavy isScaleA i).2 < 2 ^ 63) →
      FuelShiftInv (runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 pStart cnt) 5 := by
  intro pStart cnt; induction cnt generalizing pStart with
  | zero => intro _ _ _; exact fuelShiftInv_pure 0 5
  | succ cnt ih =>
    intro h144 h18 hb
    have hb0 := hb pStart le_rfl (by omega)
    change FuelShiftInv (fun q => match phaseN1Schedule m isHeavy isScaleA pStart with
      | (n1Out, n1In) => do
        let r ← runTrialsModel C m hm1 isHeavy pStart s0Fp32 detSqFp32 n1Out n1In 18 q
        if r.1 = 0 then runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 (pStart + 1) cnt r.2 else pure r) 5
    dsimp only
    refine fuelShiftInv_bind
      (c2 := fun a q => if a = 0 then runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 (pStart + 1) cnt q else pure (a, q))
      (runTrialsModel_fuelShiftInv C hm1 isHeavy hCV (show pStart < 144 by omega) (fun h => by have := h18 h; omega) hs0Lo hs0Hi hdetLo hdetHi hb0.1 hb0.2 18)
      fun a => ?_
    split_ifs
    · exact ih (pStart + 1) (by omega) (fun h => by have := h18 h; omega) fun i h1 h2 => hb i (by omega) (by omega)
    · exact fuelShiftInv_pure a 5

/-- Exact `PaddedTickDom` for `runPhaseModel` (`m * maxPhaseKleinCalls` draws). -/
theorem runPhaseModel_paddedTickDom {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    {m s0Fp32 detSqFp32 : Nat} (hm1 : 1 ≤ m) (isHeavy isScaleA : Bool)
    (hCV : ContractTowerValid C m detSqFp32)
    (hs0Lo : (dimParams m).s0LightFp32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105) :
    ∀ pStart cnt q,
      pStart + cnt ≤ 144 →
      (isHeavy = false → pStart + cnt ≤ 18) →
      (∀ i, pStart ≤ i → i < pStart + cnt →
        (phaseN1Schedule m isHeavy isScaleA i).1 < 2 ^ 63 ∧
        (phaseN1Schedule m isHeavy isScaleA i).2 < 2 ^ 63) →
      PaddedTickDom klein1DCondDomDist
        (runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 pStart cnt q) q
        (fun _ => 0) (m * maxPhaseKleinCalls m isHeavy isScaleA pStart cnt) := by
  intro pStart cnt; induction cnt generalizing pStart with
  | zero =>
    intro q _ _ _; unfold runPhaseModel maxPhaseKleinCalls
    simp only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero]
    exact paddedTickDom_pure _ 0 q (fun _ => 0)
  | succ cnt ih =>
    intro q h144 h18 hb
    have hb0 := hb pStart le_rfl (by omega)
    set s0 := phaseN1Schedule m isHeavy isScaleA pStart
    have hsum_eq : maxPhaseKleinCalls m isHeavy isScaleA pStart (cnt + 1) =
        18 * maxTowerRunKleinCalls m isHeavy s0.1 s0.2 + maxPhaseKleinCalls m isHeavy isScaleA (pStart + 1) cnt := by
      unfold maxPhaseKleinCalls
      rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_comm]
      have hsched : ∀ i, phaseN1Sched m isHeavy isScaleA i = phaseN1Schedule m isHeavy isScaleA i := fun _ => rfl
      simp_rw [hsched]
      congr 1; exact Finset.sum_congr rfl fun idx _ => by rw [show pStart + (idx + 1) = (pStart + 1) + idx by omega]
    unfold runPhaseModel
    have h1 := paddedTickDom_add_const
      (runTrialsModel_paddedTickDom C hm1 isHeavy hCV (pIdx := pStart) (by omega) (fun h => by have := h18 h; omega) hs0Lo hs0Hi hdetLo hdetHi hb0.1 hb0.2 18 q)
      (m * maxPhaseKleinCalls m isHeavy isScaleA (pStart + 1) cnt)
    rw [show 18 * (m * maxTowerRunKleinCalls m isHeavy s0.1 s0.2) +
          m * maxPhaseKleinCalls m isHeavy isScaleA (pStart + 1) cnt =
          m * maxPhaseKleinCalls m isHeavy isScaleA pStart (cnt + 1) by rw [hsum_eq]; ring] at h1
    refine paddedTickDom_bind (c2 := fun a q' =>
        if a = 0 then runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 (pStart + 1) cnt q' else pure (a, q')) h1 fun r _ => ?_
    rw [Nat.zero_add]; split_ifs
    · exact ih (pStart + 1) r.2 (by omega) (fun h => by have := h18 h; omega) fun i h1' h2' => hb i (by omega) (by omega)
    · exact paddedTickDom_mono (paddedTickDom_pure _ r.1 r.2 (fun _ => 0)) (fun _ => le_rfl) (Nat.zero_le _)

/-- Every `runPhaseModel` outcome has code `0` or `1`. -/
theorem runPhaseModel_code_01 {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (m : Nat) (hm1 : 1 ≤ m) (isHeavy isScaleA : Bool) (s0Fp32 detSqFp32 : Nat) :
    ∀ pStart cnt q r, r ∈ support (runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 pStart cnt q) →
      r.1 = 0 ∨ r.1 = 1 := by
  intro pStart cnt; induction cnt generalizing pStart with
  | zero => intro q r hr; unfold runPhaseModel at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; rw [hr]; exact Or.inl rfl
  | succ cnt ih =>
    intro q r hr; unfold runPhaseModel at hr
    simp only [support_bind, Set.mem_iUnion] at hr
    rcases hr with ⟨r1, hr1, hr⟩
    split_ifs at hr with h0
    · exact ih (pStart + 1) r1.2 r hr
    · simp only [support_pure, Set.mem_singleton_iff] at hr; rw [hr]
      exact runTrialsModel_code_01 C m hm1 isHeavy pStart s0Fp32 detSqFp32 _ _ 18 q r1 hr1

/-- Sequential continuation miss bound: running `c1` then (if `r.1 = 0`) `c2` with fuel `q ≥ B1 + B2 + 5`. -/
theorem seq_miss_le_second {c1 : Nat → ProbComp (Nat × Nat)} {c2 : Nat → ProbComp (Nat × Nat)}
    {q B1 B2 : Nat} {p2 : ℝ≥0∞}
    (hq1 : ∀ r, r ∈ support (c1 q) → r.2 ≤ q)
    (hcode1 : ∀ r, r ∈ support (c1 q) → r.1 = 0 ∨ r.1 = 1)
    (h2 : ∀ q', B2 + 5 ≤ q' → Pr{let r ← c2 q'}[r.1 ≠ 1] ≤ p2)
    (hf : B1 + B2 + 5 ≤ q) :
    Pr{let r ← (do let r1 ← c1 q; if r1.1 = 0 then c2 r1.2 else pure r1)}[r.1 ≠ 1] ≤
      p2 + Pr{let r1 ← c1 q}[B1 < q - r1.2] := by
  let _ : MeasurableSpace (Nat × Nat) := ⊤; have : DiscreteMeasurableSpace (Nat × Nat) := ⟨fun _ => trivial⟩
  rw [prEvent_bind_eq_lintegral_of_discrete]
  have h1 : (∫⁻ r1 : Nat × Nat, (if B1 < q - r1.2 then (1 : ℝ≥0∞) else 0) ∂𝒟[c1 q]) =
      Pr{let r1 ← c1 q}[B1 < q - r1.2] := by
    rw [prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
    exact lintegral_congr fun r => by
      by_cases h : B1 < q - r.2
      · have hm' : r ∈ ({r : Nat × Nat | B1 < q - r.2} : Set (Nat × Nat)) := h
        simp only [h, ↓reduceIte, Set.indicator_of_mem hm', Pi.one_apply]
      · have hnm' : r ∉ ({r : Nat × Nat | B1 < q - r.2} : Set (Nat × Nat)) := h
        simp only [h, ↓reduceIte, Set.indicator_of_notMem hnm']
  have h2_c : (∫⁻ _ : Nat × Nat, p2 ∂𝒟[c1 q]) = p2 := by
    rw [lintegral_const, show 𝒟[c1 q] Set.univ = 1 from MeasureTheory.measure_univ, mul_one]
  rw [← h2_c, ← h1, ← lintegral_add_left measurable_const]
  refine lintegral_mono_ae (evalDist.ae_of_forall_mem_support (c1 q) _ MeasurableSet.of_discrete fun r1 hr1 => ?_)
  by_cases hov : B1 < q - r1.2
  · simp only [hov, ↓reduceIte]
    refine le_trans ?_ le_add_self
    split_ifs <;> (rw [prEvent_eq_evalDist_of_discrete]; exact MeasureTheory.prob_le_one)
  · simp only [hov, ↓reduceIte, add_zero]
    rcases hcode1 r1 hr1 with h0 | h1'
    · simp only [h0, ↓reduceIte]; exact h2 r1.2 (by have := hq1 r1 hr1; omega)
    · simp only [h1', show (1 : Nat) ≠ 0 by decide, ↓reduceIte, prEvent_pure]; norm_num

/-- Sequential continuation miss bound keeping the FIRST stage. -/
theorem seq_miss_le_first {c1 : Nat → ProbComp (Nat × Nat)} {c2 : Nat → ProbComp (Nat × Nat)}
    (q : Nat) (hcode1 : ∀ r, r ∈ support (c1 q) → r.1 = 0 ∨ r.1 = 1) :
    Pr{let r ← (do let r1 ← c1 q; if r1.1 = 0 then c2 r1.2 else pure r1)}[r.1 ≠ 1] ≤
      Pr{let r1 ← c1 q}[r1.1 ≠ 1] := by
  let _ : MeasurableSpace (Nat × Nat) := ⊤; have : DiscreteMeasurableSpace (Nat × Nat) := ⟨fun _ => trivial⟩
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete,
      ← lintegral_indicator_one MeasurableSet.of_discrete]
  refine lintegral_mono_ae (evalDist.ae_of_forall_mem_support (c1 q) _ MeasurableSet.of_discrete fun r1 hr1 => ?_)
  rcases hcode1 r1 hr1 with h0 | h1
  · have hm : r1 ∈ ({r : Nat × Nat | r.1 ≠ 1} : Set (Nat × Nat)) := by simp only [Set.mem_ofPred_eq, h0]; decide
    simp only [h0, ↓reduceIte, Set.indicator_of_mem hm, Pi.one_apply, prEvent_eq_evalDist_of_discrete]
    exact MeasureTheory.prob_le_one
  · have hnm : r1 ∉ ({r : Nat × Nat | r.1 ≠ 1} : Set (Nat × Nat)) := by simp only [Set.mem_ofPred_eq, h1, ne_eq, not_true_eq_false, not_false_eq_true]
    simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, prEvent_pure, ne_eq, not_true_eq_false,
      Set.indicator_of_notMem hnm, le_refl]

/-- Peel `idx < cnt` prefix primes off `runPhaseModel`, isolating prime `pStart + idx` with fuel `≥ 18 * B_one + 5`. -/
theorem runPhaseModel_miss_le_at {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    {m s0Fp32 detSqFp32 : Nat} (hm1 : 1 ≤ m) (isHeavy isScaleA : Bool)
    (hCV : ContractTowerValid C m detSqFp32)
    (hs0Lo : (dimParams m).s0LightFp32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    {pStart cnt idx q B_pre : Nat} (hidx : idx < cnt) (h144 : pStart + cnt ≤ 144)
    (h18 : isHeavy = false → pStart + cnt ≤ 18)
    (hb : ∀ i, pStart ≤ i → i < pStart + cnt →
      (phaseN1Schedule m isHeavy isScaleA i).1 < 2 ^ 63 ∧
      (phaseN1Schedule m isHeavy isScaleA i).2 < 2 ^ 63 ∧
      10 ^ 14 ≤ m * maxTowerRunKleinCalls m isHeavy (phaseN1Schedule m isHeavy isScaleA i).1 (phaseN1Schedule m isHeavy isScaleA i).2)
    (hBpre : m * maxPhaseKleinCalls m isHeavy isScaleA pStart idx ≤ B_pre)
    (hf : chebTickBudget B_pre + 18 * chebTickBudget (m * maxTowerRunKleinCalls m isHeavy
        (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).1
        (phaseN1Schedule m isHeavy isScaleA (pStart + idx)).2) + 5 ≤ q) :
    let s := phaseN1Schedule m isHeavy isScaleA (pStart + idx)
    let B_one := chebTickBudget (m * maxTowerRunKleinCalls m isHeavy s.1 s.2)
    Pr{let r ← runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 pStart cnt q}[r.1 ≠ 1] ≤
      (Pr{let r ← oneTrialModel C m hm1 isHeavy (pStart + idx) s0Fp32 detSqFp32 s.1 s.2 (B_one + 5)}[r.1 ≠ 1]) ^ 18 +
      (19 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := by
  intro s B_one
  have hsplit : ∀ (p0 n1 n2 qt : Nat),
      runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 p0 (n1 + n2) qt =
        (do let r1 ← runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 p0 n1 qt
            if r1.1 = 0 then runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 (p0 + n1) n2 r1.2
            else pure r1) := by
    intro p0 n1; induction n1 generalizing p0 with
    | zero => intro n2 qt; simp only [Nat.zero_add, Nat.add_zero, runPhaseModel, pure_bind, ↓reduceIte]
    | succ n1 ih =>
      intro n2 qt
      rw [show n1 + 1 + n2 = (n1 + n2) + 1 by omega]
      conv_lhs => unfold runPhaseModel
      conv_rhs => arg 1; unfold runPhaseModel
      rw [bind_assoc]
      refine congrArg (Bind.bind _) (funext fun r => ?_)
      split_ifs with h0
      · rw [ih (p0 + 1) n2 r.2, show p0 + 1 + n1 = p0 + (n1 + 1) by omega]
      · rw [pure_bind, ite_eq_right h0]
  have hcnt : cnt = idx + (cnt - idx) := by omega
  rw [hcnt, hsplit pStart idx (cnt - idx) q]
  have htail_miss : ∀ q', 18 * B_one + 5 ≤ q' →
      Pr{let r ← runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 (pStart + idx) (cnt - idx) q'}[r.1 ≠ 1] ≤
        (Pr{let r ← oneTrialModel C m hm1 isHeavy (pStart + idx) s0Fp32 detSqFp32 s.1 s.2 (B_one + 5)}[r.1 ≠ 1]) ^ 18 +
        (18 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := fun q' hq' => by
    rw [show cnt - idx = (cnt - idx - 1) + 1 by omega]; unfold runPhaseModel
    refine (seq_miss_le_first q' (runTrialsModel_code_01 C m hm1 isHeavy (pStart + idx) s0Fp32 detSqFp32 _ _ 18 q')).trans ?_
    rw [runTrialsModel_eq_iterTrials]
    have hbi := hb (pStart + idx) (by omega) (by omega)
    exact iterTrials_miss_prob_le
      (oneTrialModel_fuelShiftInv C hm1 isHeavy hCV (by omega) (fun h => by have := h18 h; omega) hs0Lo hs0Hi hdetLo hdetHi hbi.1 hbi.2.1)
      (oneTrialModel_code_01 C m hm1 isHeavy (pStart + idx) s0Fp32 detSqFp32 s.1 s.2)
      (oneTrialModel_ov_le C hm1 isHeavy hCV (by omega) (fun h => by have := h18 h; omega) hs0Lo hs0Hi hdetLo hdetHi hbi.1 hbi.2.1 hbi.2.2)
      18 q' hq'
  by_cases h0 : idx = 0
  · subst h0
    simp only [Nat.add_zero, runPhaseModel, ↓reduceIte, pure_bind] at hf ⊢
    have hB1_eq : B_one = chebTickBudget (m * maxTowerRunKleinCalls m isHeavy
        (phaseN1Schedule m isHeavy isScaleA pStart).1 (phaseN1Schedule m isHeavy isScaleA pStart).2) := by
      dsimp only [B_one, s]; rw [Nat.add_zero]
    rw [hB1_eq]
    have h1 : 18 * chebTickBudget (m * maxTowerRunKleinCalls m isHeavy
        (phaseN1Schedule m isHeavy isScaleA pStart).1 (phaseN1Schedule m isHeavy isScaleA pStart).2) + 5 ≤ q := by omega
    exact (htail_miss q (by rw [hB1_eq]; exact h1)).trans (add_le_add le_rfl (by
      have : (18 : ℝ≥0∞) ≤ 19 := by norm_num
      exact mul_le_mul_of_nonneg_right this zero_le))
  · have hdom_pre := paddedTickDom_mono
      (runPhaseModel_paddedTickDom C hm1 isHeavy isScaleA hCV hs0Lo hs0Hi hdetLo hdetHi pStart idx q (by omega)
        (fun h => by have := h18 h; omega)
        (fun i h1 h2 => ⟨(hb i h1 (by omega)).1, (hb i h1 (by omega)).2.1⟩))
      (fun _ => le_rfl) hBpre
    have h14 : 10 ^ 14 ≤ B_pre := by
      have hb0 := hb pStart le_rfl (by omega)
      have hle : maxTowerRunKleinCalls m isHeavy (phaseN1Schedule m isHeavy isScaleA pStart).1
          (phaseN1Schedule m isHeavy isScaleA pStart).2 ≤ maxPhaseKleinCalls m isHeavy isScaleA pStart idx := by
        unfold maxPhaseKleinCalls
        have hsched : phaseN1Sched m isHeavy isScaleA (pStart + 0) = phaseN1Schedule m isHeavy isScaleA pStart := by
          rw [Nat.add_zero]; rfl
        have h1 : 18 * maxTowerRunKleinCalls m isHeavy (phaseN1Sched m isHeavy isScaleA (pStart + 0)).1
            (phaseN1Sched m isHeavy isScaleA (pStart + 0)).2 ≤
            ∑ i ∈ Finset.range idx, 18 * maxTowerRunKleinCalls m isHeavy (phaseN1Sched m isHeavy isScaleA (pStart + i)).1
              (phaseN1Sched m isHeavy isScaleA (pStart + i)).2 :=
          Finset.single_le_sum (f := fun i => 18 * maxTowerRunKleinCalls m isHeavy
            (phaseN1Sched m isHeavy isScaleA (pStart + i)).1 (phaseN1Sched m isHeavy isScaleA (pStart + i)).2)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < idx))
        rw [hsched] at h1; omega
      exact hb0.2.2.trans ((Nat.mul_le_mul_left m hle).trans hBpre)
    have hseq := seq_miss_le_second hdom_pre.1
      (runPhaseModel_code_01 C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 pStart idx q)
      htail_miss hf
    have h18 : (18 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) + ENNReal.ofReal (3 / 10 ^ 12) =
        (19 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := by
      have : (19 : ℝ≥0∞) = (18 : ℝ≥0∞) + 1 := by norm_num
      rw [this, add_mul, one_mul]
    have hov : Pr{let r1 ← runPhaseModel C m hm1 isHeavy isScaleA s0Fp32 detSqFp32 pStart idx q}[
        chebTickBudget B_pre < q - r1.2] ≤ ENNReal.ofReal (3 / 10 ^ 12) :=
      (prEvent_ticks_gt_chebyshev_cap (le_trans (by decide) h14) (chebTickBudget_ge_real _) hdom_pre).trans
        (ENNReal.ofReal_le_ofReal (cheb_cap_lt_3e_12 h14))
    exact hseq.trans ((add_le_add le_rfl hov).trans (by rw [add_assoc, h18]))

/-- Helper: `fullSweepModel` expressed cleanly as 3 chained `runPhaseModel` calls when `.active m detSqFp32`. -/
private theorem fullSweepModel_active_miss_eq {p k m detSqFp32 : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (hSt0 : C.step0Outcome = .active m detSqFp32) (hm1 : 1 ≤ m) :
    let dp := dimParams m
    let p1 := fun q => if dp.isTwoScale then runPhaseModel C m hm1 false true dp.s0ScaleAFp32 detSqFp32 7 (dp.nScaleAPrimes - 7) q else pure (0, q)
    let p2 := fun q => runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes q
    let p3 := fun q => runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) q
    Pr{let b ← fullSweepModel C}[b = false] =
      Pr{let r ← (do
         let r1 ← p1 dp.tCap
         if r1.1 = 0 then
           (do let r2 ← p2 r1.2
               if r2.1 = 0 then p3 r2.2 else pure r2)
         else pure r1)}[r.1 ≠ 1] := by
  intro dp p1 p2 p3
  have hcode1 : ∀ q r, r ∈ support (p1 q) → r.1 = 0 ∨ r.1 = 1 := fun q r hr => by
    dsimp only [p1] at hr; split_ifs at hr
    · exact runPhaseModel_code_01 C m hm1 false true dp.s0ScaleAFp32 detSqFp32 7 (dp.nScaleAPrimes - 7) q r hr
    · rw [support_pure, Set.mem_singleton_iff] at hr; rw [hr]; exact Or.inl rfl
  have hcode2 : ∀ q r, r ∈ support (p2 q) → r.1 = 0 ∨ r.1 = 1 :=
    runPhaseModel_code_01 C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes
  have hcode3 : ∀ q r, r ∈ support (p3 q) → r.1 = 0 ∨ r.1 = 1 :=
    runPhaseModel_code_01 C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes)
  let _ : MeasurableSpace (Nat × Nat) := ⊤; have : DiscreteMeasurableSpace (Nat × Nat) := ⟨fun _ => trivial⟩
  unfold fullSweepModel; rw [hSt0]; dsimp only; rw [dite_eq_left hm1]
  have hL : (if dp.isTwoScale = true then do
        let r1 ← runPhaseModel C m hm1 false true dp.s0ScaleAFp32 detSqFp32 7 (dp.nScaleAPrimes - 7) dp.tCap
        if r1.1 = 1 then pure true else if r1.1 ≠ 0 then pure false else do
          let r2 ← runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes r1.2
          if r2.1 = 1 then pure true else if r2.1 ≠ 0 then pure false else do
            let r3 ← runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) r2.2
            pure (r3.1 == 1)
      else do
        let r1 ← pure (0, dp.tCap)
        if r1.1 = 1 then pure true else if r1.1 ≠ 0 then pure false else do
          let r2 ← runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes r1.2
          if r2.1 = 1 then pure true else if r2.1 ≠ 0 then pure false else do
            let r3 ← runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) r2.2
            pure (r3.1 == 1)) =
      (do let r1 ← p1 dp.tCap
          if r1.1 = 1 then pure true else if r1.1 ≠ 0 then pure false else do
            let r2 ← p2 r1.2
            if r2.1 = 1 then pure true else if r2.1 ≠ 0 then pure false else do
              let r3 ← p3 r2.2
              pure (r3.1 == 1)) := by
    dsimp only [p1, p2, p3]; split_ifs <;> rfl
  rw [hL, prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_congr_ae (evalDist.ae_of_forall_mem_support (p1 dp.tCap) _ MeasurableSet.of_discrete fun r1 hr1 => ?_)
  rcases hcode1 dp.tCap r1 hr1 with h10 | h11
  · simp only [h10, show (0 : Nat) ≠ 1 by decide, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    refine lintegral_congr_ae (evalDist.ae_of_forall_mem_support (p2 r1.2) _ MeasurableSet.of_discrete fun r2 hr2 => ?_)
    rcases hcode2 r1.2 r2 hr2 with h20 | h21
    · simp only [h20, show (0 : Nat) ≠ 1 by decide, not_true_eq_false, ↓reduceIte]
      rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
      refine lintegral_congr_ae (evalDist.ae_of_forall_mem_support (p3 r2.2) _ MeasurableSet.of_discrete fun r3 hr3 => ?_)
      dsimp only
      rw [prEvent_pure]
      rcases hcode3 r2.2 r3 hr3 with h30 | h31
      · simp only [h30, show ((0 : Nat) == 1) = false by decide, show (0 : Nat) ≠ 1 by decide,
          Set.indicator, Set.mem_ofPred_eq, not_false_eq_true, ↓reduceIte, Pi.one_apply]
      · simp only [h31, beq_self_eq_true, Bool.true_eq_false, Set.indicator, Set.mem_ofPred_eq, not_true_eq_false, ↓reduceIte]
    · simp only [h21, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, prEvent_pure, Bool.true_eq_false, not_true_eq_false]
  · simp only [h11, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, prEvent_pure, Bool.true_eq_false, show ¬((1 : Nat) ≠ 1) by decide]

/-- **Master Outer-Sweep Reduction (`fullSweepModel_miss_le_of_good_prime`):**
Given ANY active prime `(isHeavy, isScaleA, pIdx)` in `fullSweepModel C`, reduces the ENTIRE
3-phase multi-prime sweep failure probability directly to `(pMiss_one)^18 + 20 * 3e-12`! -/
theorem fullSweepModel_miss_le_of_good_prime {p k m detSqFp32 : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (hSt0 : C.step0Outcome = .active m detSqFp32)
    (hCV : ContractTowerValid C m detSqFp32)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (isHeavy isScaleA : Bool) (pIdx : Nat)
    (hInPhase :
      let dp := dimParams m
      (isHeavy = false ∧ isScaleA = true ∧ dp.isTwoScale = true ∧ 7 ≤ pIdx ∧ pIdx < dp.nScaleAPrimes) ∨
      (isHeavy = false ∧ isScaleA = false ∧ pIdx < dp.nLightPrimes) ∨
      (isHeavy = true ∧ isScaleA = false ∧ dp.nLightPrimes ≤ pIdx ∧ pIdx < dp.jMax)) :
    let dp := dimParams m
    let hm1 : 1 ≤ m := by have := hCV.1; omega
    let s0Fp32 := if isHeavy then dp.s0HeavyFp32 else if isScaleA then dp.s0ScaleAFp32 else dp.s0LightFp32
    let s := phaseN1Schedule m isHeavy isScaleA pIdx
    let B_one := chebTickBudget (m * maxTowerRunKleinCalls m isHeavy s.1 s.2)
    Pr{let b ← fullSweepModel C}[b = false] ≤
      (Pr{let r ← oneTrialModel C m hm1 isHeavy pIdx s0Fp32 detSqFp32 s.1 s.2 (B_one + 5)}[r.1 ≠ 1]) ^ 18 +
      (20 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := by
  intro dp hm1 s0Fp32 s B_one
  have hm40 : 40 ≤ m := hCV.1
  have hm65 : m ≤ 65 := by have := hCV.2.1; have := hCV.2.2.1; omega
  have hs0B := dimParams_s0_bounds ⟨m - 40, by omega⟩
  have hs0G := dimParams_s0_ge_light ⟨m - 40, by omega⟩
  have hdv := dimParams_all_valid ⟨m - 40, by omega⟩
  have hpb := phaseN1_bounds hm40 hm65
  simp only [show 40 + (m - 40) = m by omega, show dimParams m = dp from rfl] at hs0B hs0G hdv hpb
  have hjMax144 : dp.jMax ≤ 144 := hdv.2.2.2.2.1
  have hnL18 : dp.nLightPrimes = 18 := hdv.2.2.2.2.2.1
  have hnL_le : dp.nLightPrimes ≤ dp.jMax := hdv.2.2.2.2.2.2.1
  have hnA_le : dp.nScaleAPrimes ≤ 9 := hdv.2.2.2.2.2.2.2.1
  have h2s_eq : dp.isTwoScale = (m == 64 || m == 65) := hdv.2.2.2.1
  rw [fullSweepModel_active_miss_eq C hSt0 hm1]
  set p1 := fun q => if dp.isTwoScale then runPhaseModel C m hm1 false true dp.s0ScaleAFp32 detSqFp32 7 (dp.nScaleAPrimes - 7) q else pure (0, q)
  set p2 := fun q => runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes q
  set p3 := fun q => runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) q
  have hp1_code : ∀ q r, r ∈ support (p1 q) → r.1 = 0 ∨ r.1 = 1 := fun q r hr => by
    dsimp only [p1] at hr; split_ifs at hr
    · exact runPhaseModel_code_01 C m hm1 false true dp.s0ScaleAFp32 detSqFp32 7 (dp.nScaleAPrimes - 7) q r hr
    · rw [support_pure, Set.mem_singleton_iff] at hr; rw [hr]; exact Or.inl rfl
  have hp2_code : ∀ q r, r ∈ support (p2 q) → r.1 = 0 ∨ r.1 = 1 :=
    runPhaseModel_code_01 C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes
  set K1 := if dp.isTwoScale then maxPhaseKleinCalls m false true 7 (dp.nScaleAPrimes - 7) else 0
  set K2 := maxPhaseKleinCalls m false false 0 dp.nLightPrimes
  set K3 := maxPhaseKleinCalls m true false dp.nLightPrimes (dp.jMax - dp.nLightPrimes)
  have hK_tot : K1 + K2 + K3 = sweepMaxKleinCalls m := rfl
  have h1_dom : ∀ q, PaddedTickDom klein1DCondDomDist (p1 q) q (fun _ => 0) (m * K1) := fun q => by
    dsimp only [p1, K1]; split_ifs with h2s
    · exact runPhaseModel_paddedTickDom C hm1 false true hCV (hs0G.2 h2s) (hs0B.2.2.2.2 h2s).2
        hdetLo hdetHi 7 (dp.nScaleAPrimes - 7) q (by omega) (fun _ => by omega)
        (fun i hi7 hi => ⟨(hpb.1 h2s i hi7 (by omega)).1, (hpb.1 h2s i hi7 (by omega)).2.1⟩)
    · rw [Nat.mul_zero]; exact paddedTickDom_pure _ 0 q (fun _ => 0)
  have h2_dom : ∀ q, PaddedTickDom klein1DCondDomDist (p2 q) q (fun _ => 0) (m * K2) := fun q =>
    runPhaseModel_paddedTickDom C hm1 false false hCV le_rfl hs0B.2.1 hdetLo hdetHi 0 dp.nLightPrimes q (by omega)
      (fun _ => by omega)
      (fun i _ hi => ⟨(hpb.2.1 i (by omega)).1, (hpb.2.1 i (by omega)).2.1⟩)
  have h19_20 : (19 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) + ENNReal.ofReal (3 / 10 ^ 12) =
      (20 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := by
    have : (20 : ℝ≥0∞) = (19 : ℝ≥0∞) + 1 := by norm_num
    rw [this, add_mul, one_mul]
  rcases hInPhase with ⟨rfl, rfl, h2s, h7, hlt⟩ | ⟨rfl, rfl, hlt⟩ | ⟨rfl, rfl, hge, hlt⟩
  · -- Case 1: Good prime in Scale-A Light (phase 1, `[7, nScaleAPrimes)`)
    change pIdx < dp.nScaleAPrimes at hlt
    dsimp only [s0Fp32, s, B_one]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (seq_miss_le_first (c1 := p1) (c2 := fun q => do let r2 ← p2 q; if r2.1 = 0 then p3 r2.2 else pure r2)
      dp.tCap (hp1_code dp.tCap)).trans ?_
    dsimp only [p1]; rw [ite_eq_left h2s]
    set idx := pIdx - 7
    have hidx : idx < dp.nScaleAPrimes - 7 := by omega
    have hpi : 7 + idx = pIdx := by omega
    have hpre_le : maxPhaseKleinCalls m false true 7 idx +
        18 * maxTowerRunKleinCalls m false (phaseN1Schedule m false true pIdx).1 (phaseN1Schedule m false true pIdx).2 ≤
        sweepMaxKleinCalls m := by
      have hsub : maxPhaseKleinCalls m false true 7 idx +
          18 * maxTowerRunKleinCalls m false (phaseN1Schedule m false true pIdx).1 (phaseN1Schedule m false true pIdx).2 ≤ K1 := by
        dsimp only [K1]; rw [ite_eq_left h2s]; unfold maxPhaseKleinCalls phaseN1Sched phaseN1Schedule
        rw [show dp.nScaleAPrimes - 7 = (idx + 1) + ((dp.nScaleAPrimes - 7) - (idx + 1)) by omega,
            Finset.sum_range_add, Finset.sum_range_succ, hpi]; omega
      omega
    have hf := chebTickBudget_split_le_tCap hm40 hm65 hpre_le
    have hm1' := runPhaseModel_miss_le_at C hm1 false true hCV (hs0G.2 h2s) (hs0B.2.2.2.2 h2s).2
      hdetLo hdetHi (pStart := 7) (cnt := dp.nScaleAPrimes - 7) (idx := idx) (q := dp.tCap) hidx (by omega) (fun _ => by omega)
      (fun i hi7 hi => hpb.1 h2s i hi7 (by omega)) (B_pre := m * maxPhaseKleinCalls m false true 7 idx) le_rfl
      (by rw [hpi]; exact hf)
    rw [hpi] at hm1'
    exact hm1'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (19 : ℝ≥0∞) ≤ 20) zero_le))
  · -- Case 2: Good prime in Scale-B Light (phase 2)
    change pIdx < dp.nLightPrimes at hlt
    dsimp only [s0Fp32, s, B_one]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hK2pre : maxPhaseKleinCalls m false false 0 pIdx +
        18 * maxTowerRunKleinCalls m false (phaseN1Schedule m false false pIdx).1 (phaseN1Schedule m false false pIdx).2 ≤ K2 := by
      dsimp only [K2]; unfold maxPhaseKleinCalls phaseN1Sched phaseN1Schedule
      rw [show dp.nLightPrimes = (pIdx + 1) + (dp.nLightPrimes - (pIdx + 1)) by omega,
          Finset.sum_range_add, Finset.sum_range_succ]; simp only [Nat.zero_add]; omega
    have hf := chebTickBudget_split_le_tCap hm40 hm65 (show (K1 + maxPhaseKleinCalls m false false 0 pIdx) +
        18 * maxTowerRunKleinCalls m false (phaseN1Schedule m false false pIdx).1 (phaseN1Schedule m false false pIdx).2 ≤
        sweepMaxKleinCalls m by omega)
    have hmiss2 : ∀ q', chebTickBudget (m * maxPhaseKleinCalls m false false 0 pIdx) +
        18 * chebTickBudget (m * maxTowerRunKleinCalls m false (phaseN1Schedule m false false pIdx).1 (phaseN1Schedule m false false pIdx).2) + 5 ≤ q' →
        Pr{let r ← (do let r2 ← p2 q'; if r2.1 = 0 then p3 r2.2 else pure r2)}[r.1 ≠ 1] ≤
          (Pr{let r ← oneTrialModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 (phaseN1Schedule m false false pIdx).1 (phaseN1Schedule m false false pIdx).2 (chebTickBudget (m * maxTowerRunKleinCalls m false (phaseN1Schedule m false false pIdx).1 (phaseN1Schedule m false false pIdx).2) + 5)}[r.1 ≠ 1]) ^ 18 +
          (19 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := by
      intro q' hq'
      refine (seq_miss_le_first (c1 := p2) (c2 := p3) q' (hp2_code q')).trans ?_
      have hm2' := runPhaseModel_miss_le_at C hm1 false false hCV le_rfl hs0B.2.1 hdetLo hdetHi
        (pStart := 0) (cnt := dp.nLightPrimes) (idx := pIdx) hlt (by omega) (fun _ => by omega)
        (fun i _ hi => hpb.2.1 i (by omega)) (B_pre := m * maxPhaseKleinCalls m false false 0 pIdx) le_rfl
        (by simpa only [Nat.zero_add] using hq')
      simpa only [Nat.zero_add] using hm2'
    by_cases h2s : dp.isTwoScale = true
    · have hK1_pos : 10 ^ 14 ≤ m * K1 := by
        dsimp only [K1]; rw [ite_eq_left h2s]
        have hnA_pos : 0 < dp.nScaleAPrimes - 7 := by
          have hm6465 : m = 64 ∨ m = 65 := by
            rw [h2s_eq] at h2s
            simp only [Bool.or_eq_true, beq_iff_eq] at h2s; exact h2s
          rcases hm6465 with rfl | rfl <;> decide
        have hb0 := hpb.1 h2s 7 le_rfl (by omega)
        have hle : maxTowerRunKleinCalls m false (phaseN1Schedule m false true 7).1 (phaseN1Schedule m false true 7).2 ≤
            maxPhaseKleinCalls m false true 7 (dp.nScaleAPrimes - 7) := by
          unfold maxPhaseKleinCalls phaseN1Sched phaseN1Schedule
          have hs := Finset.single_le_sum (f := fun i => 18 * maxTowerRunKleinCalls m false
            (if false = true then (1, (dimParams m).n1Heavy) else if true = true then (1024, scaleAN1Div1024 m (7 + i)) else (1024, lightN1Div1024 m (7 + i))).1
            (if false = true then (1, (dimParams m).n1Heavy) else if true = true then (1024, scaleAN1Div1024 m (7 + i)) else (1024, lightN1Div1024 m (7 + i))).2)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hnA_pos)
          simp only [Nat.add_zero, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          omega
        exact hb0.2.2.trans (Nat.mul_le_mul_left m hle)
      have hdom1 := h1_dom dp.tCap
      have hseq := seq_miss_le_second (c1 := p1)
        (c2 := fun q => do let r2 ← p2 q; if r2.1 = 0 then p3 r2.2 else pure r2)
        (B1 := chebTickBudget (m * K1))
        (B2 := chebTickBudget (m * maxPhaseKleinCalls m false false 0 pIdx) +
          18 * chebTickBudget (m * maxTowerRunKleinCalls m false (phaseN1Schedule m false false pIdx).1 (phaseN1Schedule m false false pIdx).2))
        hdom1.1 (hp1_code dp.tCap) hmiss2 (by
          have hcap := sweepMaxKleinCalls_le_tCap ⟨m - 40, by omega⟩
          simp only [show 40 + (m - 40) = m by omega, show dimParams m = dp from rfl] at hcap
          have hsum : m * K1 + m * maxPhaseKleinCalls m false false 0 pIdx +
              18 * (m * maxTowerRunKleinCalls m false (phaseN1Schedule m false false pIdx).1 (phaseN1Schedule m false false pIdx).2) ≤
              m * sweepMaxKleinCalls m := by
            have h1 : K1 + maxPhaseKleinCalls m false false 0 pIdx +
                18 * maxTowerRunKleinCalls m false (phaseN1Schedule m false false pIdx).1 (phaseN1Schedule m false false pIdx).2 ≤
                sweepMaxKleinCalls m := by omega
            calc _ = m * (K1 + maxPhaseKleinCalls m false false 0 pIdx +
                  18 * maxTowerRunKleinCalls m false (phaseN1Schedule m false false pIdx).1 (phaseN1Schedule m false false pIdx).2) := by ring
              _ ≤ m * sweepMaxKleinCalls m := Nat.mul_le_mul_left m h1
          have hmul : 21 * 30 * (m * K1) + 21 * 30 * (m * maxPhaseKleinCalls m false false 0 pIdx) +
              18 * (21 * 30 * (m * maxTowerRunKleinCalls m false (phaseN1Schedule m false false pIdx).1 (phaseN1Schedule m false false pIdx).2)) ≤
              21 * 30 * (m * sweepMaxKleinCalls m) := by
            calc _ = 21 * 30 * (m * K1 + m * maxPhaseKleinCalls m false false 0 pIdx +
                  18 * (m * maxTowerRunKleinCalls m false (phaseN1Schedule m false false pIdx).1 (phaseN1Schedule m false false pIdx).2)) := by ring
              _ ≤ _ := Nat.mul_le_mul_left (21 * 30) hsum
          unfold chebTickBudget
          have h1 : (21 * 30 * (m * K1) + 19) / 20 ≤ (63 * (m * K1) + 1) / 2 := by omega
          have h2 : (21 * 30 * (m * maxPhaseKleinCalls m false false 0 pIdx) + 19) / 20 ≤
              (63 * (m * maxPhaseKleinCalls m false false 0 pIdx) + 1) / 2 := by omega
          have h3 : (21 * 30 * (m * maxTowerRunKleinCalls m false (phaseN1Schedule m false false pIdx).1 (phaseN1Schedule m false false pIdx).2) + 19) / 20 ≤
              (63 * (m * maxTowerRunKleinCalls m false (phaseN1Schedule m false false pIdx).1 (phaseN1Schedule m false false pIdx).2) + 1) / 2 := by omega
          have h4 : (63 * (m * sweepMaxKleinCalls m)) / 2 = (21 * 30 * (m * sweepMaxKleinCalls m)) / 20 := by omega
          omega)
      have hov1 := (prEvent_ticks_gt_chebyshev_cap (le_trans (by decide) hK1_pos) (chebTickBudget_ge_real _) hdom1).trans
        (ENNReal.ofReal_le_ofReal (cheb_cap_lt_3e_12 hK1_pos))
      exact hseq.trans ((add_le_add le_rfl hov1).trans (by rw [add_assoc, h19_20]))
    · dsimp only [p1]; rw [ite_eq_right h2s, pure_bind, ite_eq_left rfl]
      exact (hmiss2 dp.tCap (by
        have hK1_0 : K1 = 0 := by dsimp only [K1]; exact ite_eq_right h2s
        rw [hK1_0, Nat.zero_add] at hf; exact hf)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (19 : ℝ≥0∞) ≤ 20) zero_le))
  · -- Case 3: Good prime in Scale-B Heavy (phase 3)
    change dp.nLightPrimes ≤ pIdx at hge
    change pIdx < dp.jMax at hlt
    dsimp only [s0Fp32, s, B_one]
    simp only [↓reduceIte]
    set idx := pIdx - dp.nLightPrimes
    have hidx : idx < dp.jMax - dp.nLightPrimes := by omega
    have hpi : dp.nLightPrimes + idx = pIdx := by omega
    have hK3pre : maxPhaseKleinCalls m true false dp.nLightPrimes idx +
        18 * maxTowerRunKleinCalls m true (phaseN1Schedule m true false pIdx).1 (phaseN1Schedule m true false pIdx).2 ≤ K3 := by
      dsimp only [K3]; unfold maxPhaseKleinCalls phaseN1Sched phaseN1Schedule
      rw [show dp.jMax - dp.nLightPrimes = (idx + 1) + (dp.jMax - dp.nLightPrimes - (idx + 1)) by omega,
          Finset.sum_range_add, Finset.sum_range_succ]; rw [hpi]; omega
    have hdom12 : PaddedTickDom klein1DCondDomDist
        (do let r1 ← p1 dp.tCap; if r1.1 = 0 then p2 r1.2 else pure r1) dp.tCap (fun _ => 0) (m * (K1 + K2)) := by
      have h1 := paddedTickDom_add_const (h1_dom dp.tCap) (m * K2)
      rw [show m * K1 + m * K2 = m * (K1 + K2) by ring] at h1
      refine paddedTickDom_bind (c2 := fun a q' => if a = 0 then p2 q' else pure (a, q')) h1 fun r1 _ => ?_
      rw [Nat.zero_add]; split_ifs
      · exact h2_dom r1.2
      · exact paddedTickDom_mono (paddedTickDom_pure _ r1.1 r1.2 (fun _ => 0)) (fun _ => le_rfl) (Nat.zero_le _)
    have hcode12 : ∀ r, r ∈ support (do let r1 ← p1 dp.tCap; if r1.1 = 0 then p2 r1.2 else pure r1) → r.1 = 0 ∨ r.1 = 1 := by
      intro r hr; simp only [support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨r1, hr1, hr⟩
      split_ifs at hr
      · exact hp2_code r1.2 r hr
      · simp only [support_pure, Set.mem_singleton_iff] at hr; rw [hr]; exact hp1_code dp.tCap r1 hr1
    have hK12_pos : 10 ^ 14 ≤ m * (K1 + K2) := by
      have hnL_pos : 0 < dp.nLightPrimes := by omega
      have hb0 := hpb.2.1 0 hnL_pos
      have hle : maxTowerRunKleinCalls m false (phaseN1Schedule m false false 0).1 (phaseN1Schedule m false false 0).2 ≤ K1 + K2 := by
        have h1 : maxTowerRunKleinCalls m false (phaseN1Schedule m false false 0).1 (phaseN1Schedule m false false 0).2 ≤ K2 := by
          dsimp only [K2]; unfold maxPhaseKleinCalls phaseN1Sched phaseN1Schedule
          have hs := Finset.single_le_sum (f := fun i => 18 * maxTowerRunKleinCalls m false
            (if false = true then (1, (dimParams m).n1Heavy) else if false = true then (1024, scaleAN1Div1024 m (0 + i)) else (1024, lightN1Div1024 m (0 + i))).1
            (if false = true then (1, (dimParams m).n1Heavy) else if false = true then (1024, scaleAN1Div1024 m (0 + i)) else (1024, lightN1Div1024 m (0 + i))).2)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hnL_pos)
          simp only [Nat.add_zero] at hs
          omega
        omega
      exact hb0.2.2.trans (Nat.mul_le_mul_left m hle)
    have hf12 : chebTickBudget (m * (K1 + K2)) +
        (chebTickBudget (m * maxPhaseKleinCalls m true false dp.nLightPrimes idx) +
          18 * chebTickBudget (m * maxTowerRunKleinCalls m true (phaseN1Schedule m true false pIdx).1 (phaseN1Schedule m true false pIdx).2)) + 5 ≤ dp.tCap := by
      have hcap := sweepMaxKleinCalls_le_tCap ⟨m - 40, by omega⟩
      simp only [show 40 + (m - 40) = m by omega, show dimParams m = dp from rfl] at hcap
      have hsum : m * (K1 + K2) + m * maxPhaseKleinCalls m true false dp.nLightPrimes idx +
          18 * (m * maxTowerRunKleinCalls m true (phaseN1Schedule m true false pIdx).1 (phaseN1Schedule m true false pIdx).2) ≤
          m * sweepMaxKleinCalls m := by
        have h1 : (K1 + K2) + maxPhaseKleinCalls m true false dp.nLightPrimes idx +
            18 * maxTowerRunKleinCalls m true (phaseN1Schedule m true false pIdx).1 (phaseN1Schedule m true false pIdx).2 ≤
            sweepMaxKleinCalls m := by omega
        calc _ = m * ((K1 + K2) + maxPhaseKleinCalls m true false dp.nLightPrimes idx +
              18 * maxTowerRunKleinCalls m true (phaseN1Schedule m true false pIdx).1 (phaseN1Schedule m true false pIdx).2) := by ring
          _ ≤ m * sweepMaxKleinCalls m := Nat.mul_le_mul_left m h1
      have hmul : 21 * 30 * (m * (K1 + K2)) + 21 * 30 * (m * maxPhaseKleinCalls m true false dp.nLightPrimes idx) +
          18 * (21 * 30 * (m * maxTowerRunKleinCalls m true (phaseN1Schedule m true false pIdx).1 (phaseN1Schedule m true false pIdx).2)) ≤
          21 * 30 * (m * sweepMaxKleinCalls m) := by
        calc _ = 21 * 30 * (m * (K1 + K2) + m * maxPhaseKleinCalls m true false dp.nLightPrimes idx +
              18 * (m * maxTowerRunKleinCalls m true (phaseN1Schedule m true false pIdx).1 (phaseN1Schedule m true false pIdx).2)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left (21 * 30) hsum
      unfold chebTickBudget
      have h1 : (21 * 30 * (m * (K1 + K2)) + 19) / 20 ≤ (63 * (m * (K1 + K2)) + 1) / 2 := by omega
      have h2 : (21 * 30 * (m * maxPhaseKleinCalls m true false dp.nLightPrimes idx) + 19) / 20 ≤
          (63 * (m * maxPhaseKleinCalls m true false dp.nLightPrimes idx) + 1) / 2 := by omega
      have h3 : (21 * 30 * (m * maxTowerRunKleinCalls m true (phaseN1Schedule m true false pIdx).1 (phaseN1Schedule m true false pIdx).2) + 19) / 20 ≤
          (63 * (m * maxTowerRunKleinCalls m true (phaseN1Schedule m true false pIdx).1 (phaseN1Schedule m true false pIdx).2) + 1) / 2 := by omega
      have h4 : (63 * (m * sweepMaxKleinCalls m)) / 2 = (21 * 30 * (m * sweepMaxKleinCalls m)) / 20 := by omega
      omega
    have hassoc :
        (do let r1 ← p1 dp.tCap; if r1.1 = 0 then (do let r2 ← p2 r1.2; if r2.1 = 0 then p3 r2.2 else pure r2) else pure r1) =
        (do let r12 ← (do let r1 ← p1 dp.tCap; if r1.1 = 0 then p2 r1.2 else pure r1)
            if r12.1 = 0 then p3 r12.2 else pure r12) := by
      rw [bind_assoc]; congr 1; funext r1
      by_cases h0 : r1.1 = 0
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte, pure_bind]
    rw [hassoc]
    have hmiss3 : ∀ q', chebTickBudget (m * maxPhaseKleinCalls m true false dp.nLightPrimes idx) +
        18 * chebTickBudget (m * maxTowerRunKleinCalls m true (phaseN1Schedule m true false pIdx).1 (phaseN1Schedule m true false pIdx).2) + 5 ≤ q' →
        Pr{let r ← p3 q'}[r.1 ≠ 1] ≤
          (Pr{let r ← oneTrialModel C m hm1 true pIdx dp.s0HeavyFp32 detSqFp32 (phaseN1Schedule m true false pIdx).1 (phaseN1Schedule m true false pIdx).2 (chebTickBudget (m * maxTowerRunKleinCalls m true (phaseN1Schedule m true false pIdx).1 (phaseN1Schedule m true false pIdx).2) + 5)}[r.1 ≠ 1]) ^ 18 +
          (19 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := by
      intro q' hq'
      have hm3 := runPhaseModel_miss_le_at C hm1 true false hCV hs0G.1 hs0B.2.2.2.1 hdetLo hdetHi
        (pStart := dp.nLightPrimes) (cnt := dp.jMax - dp.nLightPrimes) (idx := idx) (q := q')
        hidx (by omega) (fun h => by cases h) (fun i h1 h2 => hpb.2.2 i (by omega) (by omega))
        (B_pre := m * maxPhaseKleinCalls m true false dp.nLightPrimes idx) le_rfl (by rw [hpi]; exact hq')
      rw [hpi] at hm3; exact hm3
    have hseq := seq_miss_le_second (c1 := fun _ => do let r1 ← p1 dp.tCap; if r1.1 = 0 then p2 r1.2 else pure r1) (c2 := p3)
      hdom12.1 hcode12 hmiss3 hf12
    have hov12 := (prEvent_ticks_gt_chebyshev_cap (le_trans (by decide) hK12_pos) (chebTickBudget_ge_real _) hdom12).trans
      (ENNReal.ofReal_le_ofReal (cheb_cap_lt_3e_12 hK12_pos))
    exact hseq.trans ((add_le_add le_rfl hov12).trans (by rw [add_assoc, h19_20]))


end Submission.Tower
