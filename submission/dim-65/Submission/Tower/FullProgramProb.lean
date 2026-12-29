import Submission.Tower.FullProgramProbBridge
import Submission.Tower.FullProgramProbTwoPrime

/-!
# End-to-End 1-FIFO `OPT-5C` Outer-Sweep Probability Proof (`FullProgramProb`)

Exposes the final master probability theorem **`fullSweepModel_prob_ge`**:
```lean
theorem fullSweepModel_prob_ge {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (hV : Step0Step1MathValid C) :
    REQUIRED_SUCCESS_PROBABILITY ≤ Pr{let b ← fullSweepModel C}[b = true]
```

**Proof Structure:**
1. **`.solved`:** `fullSweepModel C = pure true`, so `Pr[b = true] = 1 ≥ 99 / 100`.
2. **`.active m detSqFp32`:**
   - Unpack `Step0MathData`, `ContractTowerValid`, and `Step1OutcomeValid` from `Step0Step1MathValid C`.
   - Normalize the active `m`-dimensional sublattice via `B_norm := normGS B_act hmk`
     (`|det B_norm| = 1`, upper-triangular with positive diagonal).
   - Derive the Step-0 suffix dual bound `dualGaussianMassNonzero B_norm (tRefOpt5C m) ≤ (228/10000) * p[jMax - 1]`
     via `suffix_dualMass_le_pMax` from `H.hsuf_gs`.
   - Invoke `exists_good_prime_or_pair_opt5c`:
     - **Single-Prime Branch (`pm100k ≤ 77420`):** Combine `fullSweepModel_miss_le_of_good_prime`,
       `oneTrialModel_miss_le_spec`, and `single_prime_miss_le_one_hundredth` to obtain
       `Pr[fullSweepModel C = false] ≤ 1 / 100`.
     - **Two-Consecutive-Prime Branch (`m ≤ 63`, `pm1 * pm2 ≤ 7742000000`):** Combine
       `fullSweepModel_miss_le_of_two_primes`, `oneTrialModel_miss_le_spec` (at both primes),
       and `two_prime_miss_le_one_hundredth` to obtain `Pr[fullSweepModel C = false] ≤ 1 / 100`.
   - Convert `Pr[b = false] ≤ 1 / 100` into `REQUIRED_SUCCESS_PROBABILITY ≤ Pr[b = true]` via
     `Pr[b = true] + Pr[b = false] = 1`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators ENNReal Matrix
open OracleComp MeasureTheory ProbabilityTheory
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open Submission.Common Submission.Math.ProthPrimes

/-- Convert `Pr[b = false] ≤ 1 / 100` to `REQUIRED_SUCCESS_PROBABILITY ≤ Pr[b = true]`. -/
private theorem prob_true_ge_required_of_false_le (c : ProbComp Bool)
    (hfalse : Pr{let b ← c}[b = false] ≤ 1 / 100) :
    REQUIRED_SUCCESS_PROBABILITY ≤ Pr{let b ← c}[b = true] := by
  let _ : MeasurableSpace Bool := ⊤
  have : DiscreteMeasurableSpace Bool := ⟨fun _ => trivial⟩
  have hsum : Pr{let b ← c}[b = true] + Pr{let b ← c}[b = false] = 1 := by
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
    have hdisj : Disjoint ({b : Bool | b = true} : Set Bool) {b : Bool | b = false} :=
      Set.disjoint_left.mpr fun b h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2; rw [h1] at h2; cases h2
    have hunion : ({b : Bool | b = true} : Set Bool) ∪ {b : Bool | b = false} = Set.univ := by
      ext b; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; cases b <;> simp only [or_true, true_or]
    rw [← MeasureTheory.measure_union hdisj MeasurableSet.of_discrete, hunion, MeasureTheory.measure_univ]
  have h100 : (99 / 100 : ℝ≥0∞) + (1 / 100 : ℝ≥0∞) = 1 := by
    rw [← ENNReal.add_div, show (99 : ℝ≥0∞) + 1 = 100 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hne : Pr{let b ← c}[b = false] ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num : (1 / 100 : ℝ≥0∞) ≠ ⊤) hfalse
  unfold REQUIRED_SUCCESS_PROBABILITY
  have h1 : (99 / 100 : ℝ≥0∞) + Pr{let b ← c}[b = false] ≤ Pr{let b ← c}[b = true] + Pr{let b ← c}[b = false] := by
    rw [hsum, ← h100]; exact add_le_add le_rfl hfalse
  exact (ENNReal.add_le_add_iff_right hne).mp h1

/-- **Master End-to-End Probability Theorem (`fullSweepModel_prob_ge`):**
For any challenge instance `(p, k, image, B, basis)` and any `Step0Step1Contract` satisfying the
pure-math contract `Step0Step1MathValid C`, the pure 1-FIFO `OPT-5C` sweep model `fullSweepModel C`
succeeds with probability `≥ REQUIRED_SUCCESS_PROBABILITY = 99 / 100`! -/
theorem fullSweepModel_prob_ge {p k : Nat} {image : Image} {B : TrialLoopBases} {basis : Basis k}
    (C : Step0Step1Contract p k image B basis)
    (hV : Step0Step1MathValid C) :
    REQUIRED_SUCCESS_PROBABILITY ≤ Pr{let b ← fullSweepModel C}[b = true] := by
  cases hSt0 : C.step0Outcome with
  | solved =>
    unfold fullSweepModel; rw [hSt0]; rw [prEvent_pure]; simp only [↓reduceIte]
    unfold REQUIRED_SUCCESS_PROBABILITY
    exact ENNReal.div_le_of_le_mul (by norm_num)
  | active m detSqFp32 =>
    apply prob_true_ge_required_of_false_le
    unfold Step0Step1MathValid at hV; rw [hSt0] at hV
    rcases hV with ⟨hmk, _, _, hCV, B_act, D_s0, η_s0, H, hStep1All⟩
    have hm40 : 40 ≤ m := H.hm40
    have hm65 : m ≤ 65 := le_trans H.hmk H.hk65
    have hm1 : 1 ≤ m := by omega
    set B_norm : Matrix (Fin m) (Fin m) ℝ := normGS B_act H.hmk
    have hdet1 : |B_norm.det| = 1 := normGS_abs_det_eq_one hm1 H.hmk H.hB_det
    have hdetNe : B_norm.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet1; norm_num at hdet1
    have hR_tri : B_norm.IsUpperTriangular := normGS_isUpperTriangular B_act H.hmk
    have hR_pos : ∀ i : Fin m, 0 < B_norm i i := normGS_diag_pos H.hmk H.hB_det
    have hprod_suf : (∏ j : Fin m, (1 + B_norm j j / tRefOpt5C m)) ≤
        ∏ j : Fin m, (1 + (step0SuffixR (m - j.val) * (10065 / 10000 : ℝ)) / tRefOpt5C m) := by
      have ht_pos : 0 < tRefOpt5C m := by
        unfold tRefOpt5C
        have hpos : ∀ i : Fin 26, 0 < tRef100kTable.getD i.val 85891 := by decide
        have h := hpos ⟨m - 40, by omega⟩
        exact div_pos (by exact_mod_cast h) (by norm_num)
      have heq : (∏ j : Fin m, (1 + B_norm j j / tRefOpt5C m)) =
          ∏ j : Fin m, (1 + Real.sqrt (gsSqR B_act j.val) /
            (Real.sqrt ((∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))) * tRefOpt5C m)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [B_norm]; rw [normGS_diag, div_div]
      rw [heq]; exact H.hsuf_prod (tRefOpt5C m) ht_pos
    have hdual_ub := suffix_dualMass_le_pMax_of_prod hm40 hm65 B_norm B_norm hdetNe hR_tri hR_pos rfl hprod_suf
    rcases exists_good_prime_or_pair_opt5c hm40 hm65 B_norm B_norm hdet1 hR_tri hR_pos rfl hdual_ub with
      ⟨S, hpm_le⟩ | ⟨hm63, pIdx, S1, S2, hpIdx, hS1H, hS1A, hS1p, hS2H, hS2A, hS2p, hprod⟩
    · -- Case 1: Single certified prime (`pm100k ≤ 77420`)
      have hsw := fullSweepModel_miss_le_of_good_prime C hSt0 hCV H.hdet_lo H.hdet_hi
        S.isHeavy S.isScaleA S.pIdx S.hactive
      have h1 := oneTrialModel_miss_le_spec C H hCV hStep1All S
      have hpow := pow_le_pow_left' h1 18
      have h20_le : (20 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) ≤ (3000 : ℝ≥0∞) * ENNReal.ofReal (3 / 10 ^ 12) :=
        mul_le_mul_of_nonneg_right (by norm_num) zero_le
      exact hsw.trans ((add_le_add hpow h20_le).trans (single_prime_miss_le_one_hundredth hpm_le))
    · -- Case 2: Two consecutive certified primes (`40 ≤ m ≤ 63`, `pm1 * pm2 ≤ 7742000000`)
      have hsw := fullSweepModel_miss_le_of_two_primes C hSt0 hCV hm63 H.hdet_lo H.hdet_hi pIdx hpIdx
      have h1 := oneTrialModel_miss_le_spec C H hCV hStep1All S1
      have h2 := oneTrialModel_miss_le_spec C H hCV hStep1All S2
      simp only [hS1H, hS1A, hS1p, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [hS2H, hS2A, hS2p, Bool.false_eq_true, ↓reduceIte] at h2
      have hpow1 := pow_le_pow_left' h1 18
      have hpow2 := pow_le_pow_left' h2 18
      have hmul := mul_le_mul' hpow1 hpow2
      exact hsw.trans ((add_le_add hmul le_rfl).trans (two_prime_miss_le_one_hundredth hprod))

end Submission.Tower
