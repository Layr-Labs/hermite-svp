import Submission.Tower.FullProgramProbHelpers

/-!
# Two-Consecutive-Prime Outer-Sweep Reduction (`FullProgramProbTwoPrime`)

Extends `FullProgramProbHelpers.fullSweepModel_miss_le_of_good_prime` to any consecutive pair of
primes `(pIdx, pIdx + 1)` with `pIdx < 18` (`40 ≤ m ≤ 63`), yielding the exact multiplicative
36-trial bound:
  `Pr[fullSweepModel C = false] ≤ p1^18 * p2^18 + 40 * ENNReal.ofReal (3 / 10^12)`!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators ENNReal
open OracleComp MeasureTheory ProbabilityTheory SampleableType
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open Submission.Math.ChebyshevCap

/-- Multiplicative miss bound for two sequential stages `(c1, c2)` where `c1` has tick overflow
`≤ ov1` above `B1` and `c2` has miss probability `≤ p2` for all fuel `q' ≥ B2 + 5`. -/
theorem seq_miss_mul_of_ov {c1 c2 : Nat → ProbComp (Nat × Nat)} {q B1 B2 : Nat} {p1 p2 ov1 : ℝ≥0∞}
    (hq1 : ∀ r, r ∈ support (c1 q) → r.2 ≤ q)
    (hcode1 : ∀ r, r ∈ support (c1 q) → r.1 = 0 ∨ r.1 = 1)
    (h1 : Pr{let r1 ← c1 q}[r1.1 ≠ 1] ≤ p1)
    (hov1 : Pr{let r1 ← c1 q}[B1 < q - r1.2] ≤ ov1)
    (h2 : ∀ q', B2 + 5 ≤ q' → Pr{let r2 ← c2 q'}[r2.1 ≠ 1] ≤ p2)
    (hf : B1 + B2 + 5 ≤ q) :
    Pr{let r ← (do let r1 ← c1 q; if r1.1 = 0 then c2 r1.2 else pure r1)}[r.1 ≠ 1] ≤
      p1 * p2 + ov1 := by
  let _ : MeasurableSpace (Nat × Nat) := ⊤; have : DiscreteMeasurableSpace (Nat × Nat) := ⟨fun _ => trivial⟩
  rw [prEvent_bind_eq_lintegral_of_discrete]
  have h1_eq : (∫⁻ r1 : Nat × Nat, (if r1.1 ≠ 1 then p2 else 0) ∂𝒟[c1 q]) =
      Pr{let r1 ← c1 q}[r1.1 ≠ 1] * p2 := by
    rw [prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete,
        ← lintegral_mul_const _ Measurable.of_discrete]
    refine lintegral_congr fun r1 => ?_
    by_cases h : r1.1 ≠ 1
    · have hm : r1 ∈ ({r : Nat × Nat | r.1 ≠ 1} : Set _) := h
      rw [ite_eq_left h, Set.indicator_of_mem hm, Pi.one_apply, one_mul]
    · have hnm : r1 ∉ ({r : Nat × Nat | r.1 ≠ 1} : Set _) := h
      rw [ite_eq_right h, Set.indicator_of_notMem hnm, zero_mul]
  have hov_eq : (∫⁻ r1 : Nat × Nat, (if B1 < q - r1.2 then (1 : ℝ≥0∞) else 0) ∂𝒟[c1 q]) =
      Pr{let r1 ← c1 q}[B1 < q - r1.2] := by
    rw [prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
    refine lintegral_congr fun r1 => ?_
    by_cases h : B1 < q - r1.2
    · have hm : r1 ∈ ({r : Nat × Nat | B1 < q - r.2} : Set _) := h
      simp only [h, ↓reduceIte, Set.indicator_of_mem hm, Pi.one_apply]
    · have hnm : r1 ∉ ({r : Nat × Nat | B1 < q - r.2} : Set _) := h
      simp only [h, ↓reduceIte, Set.indicator_of_notMem hnm]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h1 zero_le) hov1)
  rw [← h1_eq, ← hov_eq, ← lintegral_add_left Measurable.of_discrete]
  refine lintegral_mono_ae (evalDist.ae_of_forall_mem_support (c1 q) _ MeasurableSet.of_discrete fun r1 hr1 => ?_)
  by_cases hov : B1 < q - r1.2
  · simp only [hov, ↓reduceIte]
    refine le_trans ?_ le_add_self
    rw [prEvent_eq_evalDist_of_discrete]; exact MeasureTheory.prob_le_one
  · simp only [hov, ↓reduceIte, add_zero]
    rcases hcode1 r1 hr1 with h0 | h1'
    · simp only [h0, ↓reduceIte]
      have hne : (0 : Nat) ≠ 1 := by decide
      rw [ite_eq_left hne]
      exact h2 r1.2 (by have := hq1 r1 hr1; omega)
    · simp only [h1', show (1 : Nat) ≠ 0 by decide, ne_eq, not_true_eq_false, ↓reduceIte, prEvent_pure]; norm_num

private theorem fullSweepModel_active_miss_eq2 {p k m detSqFp32 : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (hSt0 : C.step0Outcome = .active m detSqFp32) (hm1 : 1 ≤ m)
    (h2s : (dimParams m).isTwoScale = false) :
    let dp := dimParams m
    let p2 := fun q => runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes q
    let p3 := fun q => runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) q
    Pr{let b ← fullSweepModel C}[b = false] =
      Pr{let r ← (do let r2 ← p2 dp.tCap; if r2.1 = 0 then p3 r2.2 else pure r2)}[r.1 ≠ 1] := by
  intro dp p2 p3
  have hcode2 := runPhaseModel_code_01 C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes
  have hcode3 := runPhaseModel_code_01 C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes)
  let _ : MeasurableSpace (Nat × Nat) := ⊤; have : DiscreteMeasurableSpace (Nat × Nat) := ⟨fun _ => trivial⟩
  unfold fullSweepModel; rw [hSt0]; dsimp only; rw [dite_eq_left hm1, h2s]
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, show (0 : Nat) ≠ 1 by decide, ne_eq, not_true_eq_false]
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  refine lintegral_congr_ae (evalDist.ae_of_forall_mem_support (p2 dp.tCap) _ MeasurableSet.of_discrete fun r2 hr2 => ?_)
  rcases hcode2 dp.tCap r2 hr2 with h20 | h21
  · simp only [h20, show (0 : Nat) ≠ 1 by decide, not_true_eq_false, ↓reduceIte]
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
    refine lintegral_congr_ae (evalDist.ae_of_forall_mem_support (p3 r2.2) _ MeasurableSet.of_discrete fun r3 hr3 => ?_)
    dsimp only; rw [prEvent_pure]
    rcases hcode3 r2.2 r3 hr3 with h30 | h31
    · simp only [h30, show ((0 : Nat) == 1) = false by decide, show (0 : Nat) ≠ 1 by decide,
        Set.indicator, Set.mem_ofPred_eq, not_false_eq_true, ↓reduceIte, Pi.one_apply]
    · simp only [h31, beq_self_eq_true, Bool.true_eq_false, Set.indicator, Set.mem_ofPred_eq, not_true_eq_false, ↓reduceIte]
  · simp only [h21, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, prEvent_pure, Bool.true_eq_false, not_true_eq_false]

/-- **Two-Consecutive-Prime Outer-Sweep Reduction (`fullSweepModel_miss_le_of_two_primes`):**
For any `40 ≤ m ≤ 63` (where `isTwoScale = false`) and ANY `pIdx < 18`, bounds `fullSweepModel`
failure by the PRODUCT of the 18-trial miss probabilities at `pIdx` (Light) and `pIdx + 1`
(Light if `pIdx + 1 < 18`, Heavy `18` if `pIdx = 17`), plus `40 * 3e-12` tick-overflow slack! -/
theorem fullSweepModel_miss_le_of_two_primes {p k m detSqFp32 : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (hSt0 : C.step0Outcome = .active m detSqFp32)
    (hCV : ContractTowerValid C m detSqFp32) (hm63 : m ≤ 63)
    (hdetLo : 2 ^ 32 ≤ detSqFp32) (hdetHi : detSqFp32 < 2 ^ 105)
    (pIdx : Nat) (hpIdx : pIdx < 18) :
    let dp := dimParams m
    let hm1 : 1 ≤ m := by have := hCV.1; omega
    let s1 := phaseN1Schedule m false false pIdx
    let B1 := chebTickBudget (m * maxTowerRunKleinCalls m false s1.1 s1.2)
    let isH2 : Bool := decide (pIdx + 1 = 18)
    let s0Fp32_2 := if isH2 then dp.s0HeavyFp32 else dp.s0LightFp32
    let s2 := phaseN1Schedule m isH2 false (pIdx + 1)
    let B2 := chebTickBudget (m * maxTowerRunKleinCalls m isH2 s2.1 s2.2)
    Pr{let b ← fullSweepModel C}[b = false] ≤
      (Pr{let r ← oneTrialModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 (B1 + 5)}[r.1 ≠ 1]) ^ 18 *
      (Pr{let r ← oneTrialModel C m hm1 isH2 (pIdx + 1) s0Fp32_2 detSqFp32 s2.1 s2.2 (B2 + 5)}[r.1 ≠ 1]) ^ 18 +
      (40 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := by
  intro dp hm1 s1 B1 isH2 s0Fp32_2 s2 B2
  have hm40 : 40 ≤ m := hCV.1
  have hm65 : m ≤ 65 := by omega
  have hs0B := dimParams_s0_bounds ⟨m - 40, by omega⟩
  have hs0G := dimParams_s0_ge_light ⟨m - 40, by omega⟩
  have hdv := dimParams_all_valid ⟨m - 40, by omega⟩
  have hpb := phaseN1_bounds hm40 hm65
  simp only [show 40 + (m - 40) = m by omega, show dimParams m = dp from rfl] at hs0B hs0G hdv hpb
  have hjMax144 : dp.jMax ≤ 144 := hdv.2.2.2.2.1
  have hnL18 : dp.nLightPrimes = 18 := hdv.2.2.2.2.2.1
  have hnL_lt : 18 < dp.jMax := by
    have hall : ∀ i : Fin 24, 18 < (dimParams (40 + i.val)).jMax := by decide
    have h := hall ⟨m - 40, by omega⟩
    simpa only [show 40 + (m - 40) = m by omega] using h
  have h2s_false : dp.isTwoScale = false := by
    rw [hdv.2.2.2.1]; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
  rw [fullSweepModel_active_miss_eq2 C hSt0 hm1 h2s_false]
  have hsplit : ∀ (isH : Bool) (s0F p0 n1 n2 qt : Nat),
      runPhaseModel C m hm1 isH false s0F detSqFp32 p0 (n1 + n2) qt =
        (do let r1 ← runPhaseModel C m hm1 isH false s0F detSqFp32 p0 n1 qt
            if r1.1 = 0 then runPhaseModel C m hm1 isH false s0F detSqFp32 (p0 + n1) n2 r1.2
            else pure r1) := by
    intro isH s0F p0 n1; induction n1 generalizing p0 with
    | zero => intro n2 qt; simp only [Nat.zero_add, Nat.add_zero, runPhaseModel, pure_bind, ↓reduceIte]
    | succ n1 ih =>
      intro n2 qt; rw [show n1 + 1 + n2 = (n1 + n2) + 1 by omega]
      conv_lhs => unfold runPhaseModel
      conv_rhs => arg 1; unfold runPhaseModel
      rw [bind_assoc]; refine congrArg (Bind.bind _) (funext fun r => ?_)
      split_ifs with h0
      · rw [ih (p0 + 1) n2 r.2, show p0 + 1 + n1 = p0 + (n1 + 1) by omega]
      · rw [pure_bind, ite_eq_right h0]
  have hbi1 := hpb.2.1 pIdx (by omega)
  have hT1_miss : ∀ q', 18 * B1 + 5 ≤ q' →
      Pr{let r ← runTrialsModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 18 q'}[r.1 ≠ 1] ≤
        (Pr{let r ← oneTrialModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 (B1 + 5)}[r.1 ≠ 1]) ^ 18 +
        (18 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := fun q' hq' => by
    rw [runTrialsModel_eq_iterTrials]
    exact iterTrials_miss_prob_le
      (oneTrialModel_fuelShiftInv C hm1 false hCV (by omega) (fun _ => hpIdx) le_rfl hs0B.2.1 hdetLo hdetHi hbi1.1 hbi1.2.1)
      (oneTrialModel_code_01 C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2)
      (oneTrialModel_ov_le C hm1 false hCV (by omega) (fun _ => hpIdx) le_rfl hs0B.2.1 hdetLo hdetHi hbi1.1 hbi1.2.1 hbi1.2.2)
      18 q' hq'
  have hT1_ov : ∀ q',
      Pr{let r ← runTrialsModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 18 q'}[
        chebTickBudget (18 * (m * maxTowerRunKleinCalls m false s1.1 s1.2)) < q' - r.2] ≤
        ENNReal.ofReal (3 / 10 ^ 12) := fun q' => by
    have hdom := runTrialsModel_paddedTickDom C hm1 false hCV (by omega) (fun _ => hpIdx) le_rfl hs0B.2.1 hdetLo hdetHi hbi1.1 hbi1.2.1 18 q'
    have h14 : 10 ^ 14 ≤ 18 * (m * maxTowerRunKleinCalls m false s1.1 s1.2) := le_trans hbi1.2.2 (Nat.le_mul_of_pos_left _ (by decide))
    exact (prEvent_ticks_gt_chebyshev_cap (le_trans (by decide) h14) (chebTickBudget_ge_real _) hdom).trans
      (ENNReal.ofReal_le_ofReal (cheb_cap_lt_3e_12 h14))
  have hK_le : maxPhaseKleinCalls m false false 0 pIdx +
      18 * maxTowerRunKleinCalls m false s1.1 s1.2 +
      18 * maxTowerRunKleinCalls m isH2 s2.1 s2.2 ≤ sweepMaxKleinCalls m := by
    have hK2 : maxPhaseKleinCalls m false false 0 pIdx +
        18 * maxTowerRunKleinCalls m false s1.1 s1.2 +
        (if pIdx + 1 < 18 then 18 * maxTowerRunKleinCalls m false s2.1 s2.2 else 0) ≤
        maxPhaseKleinCalls m false false 0 dp.nLightPrimes := by
      rw [hnL18]; dsimp only [s1, s2]; unfold maxPhaseKleinCalls phaseN1Sched phaseN1Schedule
      by_cases h17 : pIdx + 1 < 18
      · rw [ite_eq_left h17, show (18 : Nat) = (pIdx + 2) + (18 - (pIdx + 2)) by omega,
            Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ]
        have hisH2 : isH2 = false := decide_eq_false (by omega)
        rw [hisH2]; simp only [Nat.zero_add]; omega
      · rw [ite_eq_right h17, Nat.add_zero]
        have hp17 : pIdx = 17 := by omega
        subst hp17; conv_rhs => rw [Finset.sum_range_succ]
    have hK3 : (if pIdx + 1 = 18 then 18 * maxTowerRunKleinCalls m true s2.1 s2.2 else 0) ≤
        maxPhaseKleinCalls m true false dp.nLightPrimes (dp.jMax - dp.nLightPrimes) := by
      by_cases h17 : pIdx + 1 = 18
      · rw [ite_eq_left h17, hnL18]; dsimp only [s2]; unfold maxPhaseKleinCalls phaseN1Sched phaseN1Schedule
        rw [show dp.jMax - 18 = 1 + (dp.jMax - 19) by omega, Finset.sum_range_add, Finset.sum_range_one]
        have hisH2 : isH2 = true := decide_eq_true h17
        rw [hisH2, h17, Nat.add_zero]; omega
      · rw [ite_eq_right h17]; exact Nat.zero_le _
    have hsw : sweepMaxKleinCalls m =
        (if dp.isTwoScale then maxPhaseKleinCalls m false true 7 (dp.nScaleAPrimes - 7) else 0) +
        maxPhaseKleinCalls m false false 0 dp.nLightPrimes +
        maxPhaseKleinCalls m true false dp.nLightPrimes (dp.jMax - dp.nLightPrimes) := rfl
    rw [hsw]
    by_cases h17 : pIdx + 1 < 18
    · have hisH2 : isH2 = false := decide_eq_false (by omega)
      rw [ite_eq_left h17] at hK2; rw [hisH2]; omega
    · have hp17 : pIdx + 1 = 18 := by omega
      have hisH2 : isH2 = true := decide_eq_true hp17
      rw [ite_eq_right h17] at hK2; rw [ite_eq_left hp17] at hK3; rw [hisH2]; omega
  have hB2_ge9 : 9 ≤ 18 * B2 := by
    have h14 : 10 ^ 14 ≤ m * maxTowerRunKleinCalls m isH2 s2.1 s2.2 := by
      by_cases h17 : pIdx + 1 = 18
      · have hisH2 : isH2 = true := decide_eq_true h17
        have hbi2 := hpb.2.2 (pIdx + 1) (by omega) (by omega)
        simpa only [s2, hisH2] using hbi2.2.2
      · have hisH2 : isH2 = false := decide_eq_false h17
        have hbi2 := hpb.2.1 (pIdx + 1) (by omega)
        simpa only [s2, hisH2] using hbi2.2.2
    dsimp only [B2]; unfold chebTickBudget; omega
  have hf_tot : chebTickBudget (m * maxPhaseKleinCalls m false false 0 pIdx) +
      (chebTickBudget (18 * (m * maxTowerRunKleinCalls m false s1.1 s1.2)) + 18 * B2 + 5) ≤ dp.tCap := by
    have hcap := sweepMaxKleinCalls_le_tCap ⟨m - 40, by omega⟩
    simp only [show 40 + (m - 40) = m by omega, show dimParams m = dp from rfl] at hcap
    have hsum : m * maxPhaseKleinCalls m false false 0 pIdx +
        18 * (m * maxTowerRunKleinCalls m false s1.1 s1.2) +
        18 * (m * maxTowerRunKleinCalls m isH2 s2.1 s2.2) ≤ m * sweepMaxKleinCalls m := by
      calc _ = m * (maxPhaseKleinCalls m false false 0 pIdx + 18 * maxTowerRunKleinCalls m false s1.1 s1.2 +
            18 * maxTowerRunKleinCalls m isH2 s2.1 s2.2) := by ring
        _ ≤ m * sweepMaxKleinCalls m := Nat.mul_le_mul_left m hK_le
    dsimp only [B2]; unfold chebTickBudget
    have h1 : (21 * 30 * (m * maxPhaseKleinCalls m false false 0 pIdx) + 19) / 20 ≤
        (63 * (m * maxPhaseKleinCalls m false false 0 pIdx) + 1) / 2 := by omega
    have h2 : (21 * 30 * (18 * (m * maxTowerRunKleinCalls m false s1.1 s1.2)) + 19) / 20 =
        567 * (m * maxTowerRunKleinCalls m false s1.1 s1.2) := by omega
    have h3 : (21 * 30 * (m * maxTowerRunKleinCalls m isH2 s2.1 s2.2) + 19) / 20 ≤
        (63 * (m * maxTowerRunKleinCalls m isH2 s2.1 s2.2) + 1) / 2 := by omega
    omega
  have h18B1_le : 18 * B1 ≤ chebTickBudget (18 * (m * maxTowerRunKleinCalls m false s1.1 s1.2)) + 9 := by
    dsimp only [B1]; unfold chebTickBudget; omega
  have hpair_miss : ∀ (q' : Nat),
      chebTickBudget (18 * (m * maxTowerRunKleinCalls m false s1.1 s1.2)) + 18 * B2 + 5 ≤ q' →
      Pr{let r ← (do let r1 ← runTrialsModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 18 q'
                     if r1.1 = 0 then runTrialsModel C m hm1 isH2 (pIdx + 1) s0Fp32_2 detSqFp32 s2.1 s2.2 18 r1.2
                     else pure r1)}[r.1 ≠ 1] ≤
        (Pr{let r ← oneTrialModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 (B1 + 5)}[r.1 ≠ 1]) ^ 18 *
        (Pr{let r ← oneTrialModel C m hm1 isH2 (pIdx + 1) s0Fp32_2 detSqFp32 s2.1 s2.2 (B2 + 5)}[r.1 ≠ 1]) ^ 18 +
        (39 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := fun q' hq' => by
    have hdom1 := runTrialsModel_paddedTickDom C hm1 false hCV (by omega) (fun _ => hpIdx) le_rfl hs0B.2.1 hdetLo hdetHi hbi1.1 hbi1.2.1 18 q'
    have hT2_miss : ∀ q2, 18 * B2 + 5 ≤ q2 →
        Pr{let r ← runTrialsModel C m hm1 isH2 (pIdx + 1) s0Fp32_2 detSqFp32 s2.1 s2.2 18 q2}[r.1 ≠ 1] ≤
          (Pr{let r ← oneTrialModel C m hm1 isH2 (pIdx + 1) s0Fp32_2 detSqFp32 s2.1 s2.2 (B2 + 5)}[r.1 ≠ 1]) ^ 18 +
          (18 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := fun q2 hq2 => by
      rw [runTrialsModel_eq_iterTrials]
      by_cases h17 : pIdx + 1 = 18
      · have hisH2 : isH2 = true := decide_eq_true h17
        have hbi2 := hpb.2.2 (pIdx + 1) (by omega) (by omega)
        have hgoal := iterTrials_miss_prob_le
          (oneTrialModel_fuelShiftInv C hm1 true hCV (by omega) (fun h => by cases h) hs0G.1 hs0B.2.2.2.1 hdetLo hdetHi hbi2.1 hbi2.2.1)
          (oneTrialModel_code_01 C m hm1 true (pIdx + 1) dp.s0HeavyFp32 detSqFp32 (phaseN1Schedule m true false (pIdx + 1)).1 (phaseN1Schedule m true false (pIdx + 1)).2)
          (oneTrialModel_ov_le C hm1 true hCV (by omega) (fun h => by cases h) hs0G.1 hs0B.2.2.2.1 hdetLo hdetHi hbi2.1 hbi2.2.1 hbi2.2.2)
          18 q2 (by simpa only [B2, s2, hisH2] using hq2)
        simpa only [s0Fp32_2, s2, B2, hisH2, ↓reduceIte, Nat.cast_ofNat] using hgoal
      · have hisH2 : isH2 = false := decide_eq_false h17
        have hbi2 := hpb.2.1 (pIdx + 1) (by omega)
        have hgoal := iterTrials_miss_prob_le
          (oneTrialModel_fuelShiftInv C hm1 false hCV (by omega) (fun _ => by omega) le_rfl hs0B.2.1 hdetLo hdetHi hbi2.1 hbi2.2.1)
          (oneTrialModel_code_01 C m hm1 false (pIdx + 1) dp.s0LightFp32 detSqFp32 (phaseN1Schedule m false false (pIdx + 1)).1 (phaseN1Schedule m false false (pIdx + 1)).2)
          (oneTrialModel_ov_le C hm1 false hCV (by omega) (fun _ => by omega) le_rfl hs0B.2.1 hdetLo hdetHi hbi2.1 hbi2.2.1 hbi2.2.2)
          18 q2 (by simpa only [B2, s2, hisH2] using hq2)
        simpa only [s0Fp32_2, s2, B2, hisH2, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat] using hgoal
    have hsm := seq_miss_mul_of_ov hdom1.1
      (runTrialsModel_code_01 C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 18 q')
      le_rfl (hT1_ov q') hT2_miss (by omega)
    have hx1 : Pr{let r ← runTrialsModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 18 q'}[r.1 ≠ 1] ≤ 1 := by
      let _ : MeasurableSpace (Nat × Nat) := ⊤; have : DiscreteMeasurableSpace (Nat × Nat) := ⟨fun _ => trivial⟩
      rw [prEvent_eq_evalDist_of_discrete]; exact MeasureTheory.prob_le_one
    have hb1 : (Pr{let r ← oneTrialModel C m hm1 isH2 (pIdx + 1) s0Fp32_2 detSqFp32 s2.1 s2.2 (B2 + 5)}[r.1 ≠ 1]) ^ 18 ≤ 1 := by
      let _ : MeasurableSpace (Nat × Nat) := ⊤; have : DiscreteMeasurableSpace (Nat × Nat) := ⟨fun _ => trivial⟩
      rw [prEvent_eq_evalDist_of_discrete]
      exact (pow_le_pow_left' MeasureTheory.prob_le_one 18).trans (one_pow 18).le
    have h1 := hT1_miss q' (by omega)
    refine hsm.trans ?_
    rw [mul_add]
    have ha1 : Pr{let r ← runTrialsModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 18 q'}[r.1 ≠ 1] *
        (Pr{let r ← oneTrialModel C m hm1 isH2 (pIdx + 1) s0Fp32_2 detSqFp32 s2.1 s2.2 (B2 + 5)}[r.1 ≠ 1]) ^ 18 ≤
        (Pr{let r ← oneTrialModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 (B1 + 5)}[r.1 ≠ 1]) ^ 18 *
        (Pr{let r ← oneTrialModel C m hm1 isH2 (pIdx + 1) s0Fp32_2 detSqFp32 s2.1 s2.2 (B2 + 5)}[r.1 ≠ 1]) ^ 18 +
        (18 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := by
      refine (mul_le_mul_of_nonneg_right h1 zero_le).trans ?_
      rw [add_mul]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hb1 zero_le).trans (mul_one _).le)
    have ha2 : Pr{let r ← runTrialsModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 18 q'}[r.1 ≠ 1] *
        ((18 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12)) ≤ (18 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) :=
      (mul_le_mul_of_nonneg_right hx1 zero_le).trans (one_mul _).le
    have htot := add_le_add (add_le_add ha1 ha2) (le_refl (ENNReal.ofReal (3 / 10 ^ 12)))
    refine htot.trans ?_; simp only [add_assoc]; refine add_le_add le_rfl ?_
    have h37 : (18 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) +
        ((18 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) + ENNReal.ofReal (3 / 10 ^ 12)) =
        (37 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := by
      have h1' : ENNReal.ofReal (3 / 10 ^ 12) = (1 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := (one_mul _).symm
      conv_lhs => rhs; rhs; rw [h1']
      rw [← add_mul, ← add_mul]; norm_num
    rw [h37]; exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have hsuff : ∀ q', chebTickBudget (18 * (m * maxTowerRunKleinCalls m false s1.1 s1.2)) + 18 * B2 + 5 ≤ q' →
      Pr{let r ← (do let r2 ← runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 pIdx (18 - pIdx) q'
                     if r2.1 = 0 then runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) r2.2 else pure r2)}[r.1 ≠ 1] ≤
        (Pr{let r ← oneTrialModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 (B1 + 5)}[r.1 ≠ 1]) ^ 18 *
        (Pr{let r ← oneTrialModel C m hm1 isH2 (pIdx + 1) s0Fp32_2 detSqFp32 s2.1 s2.2 (B2 + 5)}[r.1 ≠ 1]) ^ 18 +
        (39 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := fun q' hq' => by
    by_cases h17 : pIdx + 1 = 18
    · have hisH2 : isH2 = true := decide_eq_true h17
      have h18m : 18 - pIdx = 1 := by omega
      have hrem : dp.jMax - dp.nLightPrimes = (dp.jMax - 19) + 1 := by omega
      rw [h18m, hrem, hnL18]
      have hcomp_eq : (do let r2 ← runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 pIdx 1 q'
                          if r2.1 = 0 then runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 18 (dp.jMax - 19 + 1) r2.2
                          else pure r2) =
          (do let r12 ← (do let r1 ← runTrialsModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 18 q'
                            if r1.1 = 0 then runTrialsModel C m hm1 true 18 dp.s0HeavyFp32 detSqFp32 (phaseN1Schedule m true false 18).1 (phaseN1Schedule m true false 18).2 18 r1.2 else pure r1)
              if r12.1 = 0 then runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 19 (dp.jMax - 19) r12.2 else pure r12) := by
        simp only [runPhaseModel, bind_assoc]; congr 1; funext r1; by_cases h0 : r1.1 = 0
        · simp only [h0, ↓reduceIte, pure_bind]
        · simp only [h0, ↓reduceIte, pure_bind]
      rw [hcomp_eq]
      let c12 : Nat → ProbComp (Nat × Nat) := fun q => do
        let r1 ← runTrialsModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 18 q
        if r1.1 = 0 then runTrialsModel C m hm1 true 18 dp.s0HeavyFp32 detSqFp32 (phaseN1Schedule m true false 18).1 (phaseN1Schedule m true false 18).2 18 r1.2 else pure r1
      have hcode12 : ∀ r, r ∈ support (c12 q') → r.1 = 0 ∨ r.1 = 1 := by
        intro r hr; dsimp only [c12] at hr; simp only [support_bind, Set.mem_iUnion] at hr; rcases hr with ⟨r1, hr1, hr⟩
        split_ifs at hr
        · exact runTrialsModel_code_01 C m hm1 true 18 dp.s0HeavyFp32 detSqFp32 _ _ 18 r1.2 r hr
        · simp only [support_pure, Set.mem_singleton_iff] at hr; rw [hr]
          exact runTrialsModel_code_01 C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 18 q' r1 hr1
      refine (seq_miss_le_first (c1 := c12) q' hcode12).trans ?_
      have hpair := hpair_miss q' hq'
      simpa only [c12, s0Fp32_2, s2, B2, hisH2, h17, ↓reduceIte] using hpair
    · have hisH2 : isH2 = false := decide_eq_false h17
      refine (seq_miss_le_first q' (runPhaseModel_code_01 C m hm1 false false dp.s0LightFp32 detSqFp32 pIdx (18 - pIdx) q')).trans ?_
      rw [show 18 - pIdx = 2 + (18 - pIdx - 2) by omega, hsplit false dp.s0LightFp32 pIdx 2 (18 - pIdx - 2) q']
      refine (seq_miss_le_first q' (runPhaseModel_code_01 C m hm1 false false dp.s0LightFp32 detSqFp32 pIdx 2 q')).trans ?_
      have hcomp_eq : runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 pIdx 2 q' =
          (do let r1 ← runTrialsModel C m hm1 false pIdx dp.s0LightFp32 detSqFp32 s1.1 s1.2 18 q'
              if r1.1 = 0 then runTrialsModel C m hm1 false (pIdx + 1) dp.s0LightFp32 detSqFp32 (phaseN1Schedule m false false (pIdx + 1)).1 (phaseN1Schedule m false false (pIdx + 1)).2 18 r1.2
              else pure r1) := by
        simp only [runPhaseModel]; congr 1; funext r1; by_cases h0 : r1.1 = 0
        · simp only [h0, ↓reduceIte]
          have hsimp : (fun r2 : Nat × Nat => if r2.1 = 0 then (pure (0, r2.2) : ProbComp _) else pure r2) = pure := by
            funext ⟨a, b⟩; by_cases ha : a = 0
            · subst ha; simp only [↓reduceIte]
            · simp only [ha, ↓reduceIte]
          rw [hsimp, bind_pure]
        · simp only [h0, ↓reduceIte]
      rw [hcomp_eq]
      have hpair := hpair_miss q' hq'
      simpa only [s0Fp32_2, s2, B2, hisH2, Bool.false_eq_true, ↓reduceIte] using hpair
  have h18_eq : dp.nLightPrimes = pIdx + (18 - pIdx) := by omega
  have hassoc1 : (do let r2 ← runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 0 dp.nLightPrimes dp.tCap
                     if r2.1 = 0 then runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) r2.2 else pure r2) =
      (do let r1 ← runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 0 pIdx dp.tCap
          if r1.1 = 0 then
            (do let r2 ← runPhaseModel C m hm1 false false dp.s0LightFp32 detSqFp32 pIdx (18 - pIdx) r1.2
                if r2.1 = 0 then runPhaseModel C m hm1 true false dp.s0HeavyFp32 detSqFp32 dp.nLightPrimes (dp.jMax - dp.nLightPrimes) r2.2 else pure r2)
          else pure r1) := by
    conv_lhs => arg 1; rw [h18_eq, hsplit false dp.s0LightFp32 0 pIdx (18 - pIdx) dp.tCap]
    rw [bind_assoc]; congr 1; funext r1; by_cases h0 : r1.1 = 0
    · simp only [h0, ↓reduceIte, Nat.zero_add]
    · simp only [h0, ↓reduceIte, pure_bind]
  rw [hassoc1]
  by_cases hp0 : pIdx = 0
  · subst hp0; simp only [runPhaseModel, pure_bind, ↓reduceIte]
    have hpre0 : maxPhaseKleinCalls m false false 0 0 = 0 := rfl
    rw [hpre0, Nat.mul_zero] at hf_tot
    have hcheb0 : chebTickBudget 0 = 0 := by decide
    rw [hcheb0, Nat.zero_add] at hf_tot
    exact (hsuff dp.tCap hf_tot).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (39 : ℝ≥0∞) ≤ 40) zero_le))
  · have hdom_pre := runPhaseModel_paddedTickDom C hm1 false false hCV le_rfl hs0B.2.1 hdetLo hdetHi 0 pIdx dp.tCap
      (by omega) (fun _ => by omega) (fun i _ hi => ⟨(hpb.2.1 i (by omega)).1, (hpb.2.1 i (by omega)).2.1⟩)
    have h14_pre : 10 ^ 14 ≤ m * maxPhaseKleinCalls m false false 0 pIdx := by
      have hb0 := hpb.2.1 0 (by omega)
      have hle : maxTowerRunKleinCalls m false (phaseN1Schedule m false false 0).1 (phaseN1Schedule m false false 0).2 ≤
          maxPhaseKleinCalls m false false 0 pIdx := by
        unfold maxPhaseKleinCalls
        have h1 := Finset.single_le_sum (f := fun i => 18 * maxTowerRunKleinCalls m false
          (phaseN1Sched m false false (0 + i)).1 (phaseN1Sched m false false (0 + i)).2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < pIdx))
        simp only [Nat.add_zero] at h1; exact le_trans (Nat.le_mul_of_pos_left _ (by decide)) h1
      exact hb0.2.2.trans (Nat.mul_le_mul_left m hle)
    have hseq := seq_miss_le_second hdom_pre.1
      (runPhaseModel_code_01 C m hm1 false false dp.s0LightFp32 detSqFp32 0 pIdx dp.tCap)
      hsuff (by omega)
    have hov_pre := (prEvent_ticks_gt_chebyshev_cap (le_trans (by decide) h14_pre) (chebTickBudget_ge_real _) hdom_pre).trans
      (ENNReal.ofReal_le_ofReal (cheb_cap_lt_3e_12 h14_pre))
    refine hseq.trans ((add_le_add le_rfl hov_pre).trans ?_)
    rw [add_assoc]; refine add_le_add le_rfl ?_
    have h40 : (39 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) + ENNReal.ofReal (3 / 10 ^ 12) =
        (40 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) := by
      have h1' : (40 : ℝ≥0∞) = (39 : ℝ≥0∞) + 1 := by norm_num
      rw [h1', add_mul, one_mul]
    rw [h40]

end Submission.Tower
