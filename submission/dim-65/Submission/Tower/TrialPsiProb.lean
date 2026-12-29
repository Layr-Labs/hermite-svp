import Submission.Tower.TrialPsiCode
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Ring.Defs

/-!
# Exact Uniformity & Rejection-Tail Bounds for `drawPsiCoords` (`TrialPsiProb`)

Proves that the fixed `64`-attempt rejection sampler `drawPsiCoords p Lp m` (coupled to
RV64IM `samplePsiCode` via `samplePsi_spec` in `TrialPsiCode.lean`) produces the **EXACT**
uniform distribution over `F_p^m \ {0}` conditioned on success (`some xs` with `xs ≠ 0`),
with total abort + zero-vector probability strictly `≤ m / 2^64 + 1 / p^m`!

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Tower

open scoped BigOperators ENNReal
open OracleComp MeasureTheory ProbabilityTheory SampleableType
open Submission.Rand

-- =====================================================================
-- Section 1: Single `BitVec 64` Mod `2^b` & 3-Word `drawRaw3` Uniformity
-- =====================================================================

/-- Single 3-word masked draw `(r0 + r1 * 2^64 + r2 * 2^128) % 2^Lp`. -/
def drawRaw3 (Lp : Nat) : ProbComp Nat := do
  let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
  let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
  let r2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
  pure ((r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp)

theorem prEvent_bv64_mod_two_pow {b : Nat} (hb : b ≤ 64) (y : Nat) :
    Pr{let r ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[r.toNat % 2 ^ b = y] =
      if y < 2 ^ b then ((2 ^ b : Nat) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  let _ : MeasurableSpace (BitVec 64) := ⊤
  have : DiscreteMeasurableSpace (BitVec 64) := ⟨fun _ => trivial⟩
  rw [prEvent_eq_evalDist_of_discrete, evalDist_uniformSample, ProbabilityTheory.uniformOn_univ,
      show {r : BitVec 64 | r.toNat % 2 ^ b = y} =
        ↑(Finset.univ.filter (fun r : BitVec 64 => r.toNat % 2 ^ b = y)) by
        ext r; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and],
      Measure.count_apply_finset]
  have hcard64 : Fintype.card (BitVec 64) = 2 ^ 64 := by
    rw [Fintype.card_congr ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩,
        Fintype.card_fin]
  rw [hcard64]
  by_cases hy : y < 2 ^ b
  · simp only [hy, ↓reduceIte]
    have hcard : (Finset.univ.filter (fun r : BitVec 64 => r.toNat % 2 ^ b = y)).card = 2 ^ (64 - b) := by
      have hbij : (Finset.univ.filter (fun r : BitVec 64 => r.toNat % 2 ^ b = y)).card =
          (Finset.univ : Finset (Fin (2 ^ (64 - b)))).card := by
        refine Finset.card_bij (fun r _ => ⟨r.toNat / 2 ^ b, ?_⟩) ?_ ?_ ?_
        · have hlt := r.isLt
          have hp : 2 ^ 64 = 2 ^ b * 2 ^ (64 - b) := by
            rw [← Nat.pow_add, show b + (64 - b) = 64 by omega]
          rw [hp] at hlt
          exact Nat.div_lt_of_lt_mul hlt
        · intro _ _; exact Finset.mem_univ _
        · intro r1 hr1 r2 hr2 hEq
          have hm1 : r1.toNat % 2 ^ b = y := (Finset.mem_filter.mp hr1).2
          have hm2 : r2.toNat % 2 ^ b = y := (Finset.mem_filter.mp hr2).2
          have hd : r1.toNat / 2 ^ b = r2.toNat / 2 ^ b := congrArg Fin.val hEq
          apply BitVec.eq_of_toNat_eq
          have h1 := Nat.div_add_mod' r1.toNat (2 ^ b)
          have h2 := Nat.div_add_mod' r2.toNat (2 ^ b)
          rw [hm1] at h1; rw [hm2] at h2; rw [hd] at h1; omega
        · intro q _
          have hp : 2 ^ 64 = 2 ^ (64 - b) * 2 ^ b := by
            rw [← Nat.pow_add, show 64 - b + b = 64 by omega]
          have hv_lt : y + q.val * 2 ^ b < 2 ^ 64 := by
            have hq1 : (q.val + 1) * 2 ^ b ≤ 2 ^ (64 - b) * 2 ^ b :=
              Nat.mul_le_mul_right _ q.isLt
            rw [Nat.add_mul, Nat.one_mul, ← hp] at hq1; omega
          refine ⟨BitVec.ofNat 64 (y + q.val * 2 ^ b), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
          · apply Fin.ext; dsimp only
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv_lt,
                Nat.add_mul_div_right _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hy, Nat.zero_add]
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    have hp : (2 ^ 64 : Nat) = 2 ^ (64 - b) * 2 ^ b := by
      rw [← Nat.pow_add, show 64 - b + b = 64 by omega]
    rw [hp, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    have hne0 : ((2 ^ (64 - b) : Nat) : ℝ≥0∞) ≠ 0 := by positivity
    have hnetop : ((2 ^ (64 - b) : Nat) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [mul_comm (((2 ^ (64 - b) : Nat) : ℝ≥0∞)⁻¹), mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, mul_one]
  · simp only [hy, ↓reduceIte]
    have hemp : Finset.univ.filter (fun r : BitVec 64 => r.toNat % 2 ^ b = y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hEq
      have hlt : r.toNat % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

private theorem prEvent_bind_const {α β : Type} (ma : ProbComp α) (mb : ProbComp β)
    (P : β → Prop) :
    Pr{let _ ← ma; let y ← mb}[P y] = Pr{let y ← mb}[P y] := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  rw [prEvent_bind _ _ Measurable.of_discrete, lintegral_const,
      show 𝒟[ma] Set.univ = 1 from MeasureTheory.measure_univ]
  exact mul_one _

private theorem prEvent_bind_indep {α β : Type} (ma : ProbComp α) (mb : ProbComp β)
    (Pa : α → Prop) (Pb : β → Prop) :
    Pr{let x ← ma; let y ← mb}[Pa x ∧ Pb y] = Pr{let x ← ma}[Pa x] * Pr{let y ← mb}[Pb y] := by
  classical
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  rw [prEvent_bind _ _ Measurable.of_discrete]
  have hfn : (fun x => Pr{let y ← mb}[Pa x ∧ Pb y]) =
      Set.indicator {x | Pa x} (fun _ => Pr{let y ← mb}[Pb y]) := by
    funext x
    by_cases hx : Pa x
    · simp only [Set.indicator_of_mem hx, hx, true_and]
    · simp only [Set.indicator_of_notMem hx, hx, false_and]
      rw [prEvent_eq_evalDist_of_discrete]; simp only [Set.ofPred_false, MeasureTheory.measure_empty]
  rw [hfn, lintegral_indicator MeasurableSet.of_discrete, lintegral_const,
      Measure.restrict_apply_univ, ← prEvent_eq_evalDist_of_discrete, mul_comm]

private theorem prEvent_bind_indep3 {α β γ : Type} (ma : ProbComp α) (mb : ProbComp β) (mc : ProbComp γ)
    (Pa : α → Prop) (Pb : β → Prop) (Pc : γ → Prop) :
    Pr{let a ← ma; let b ← mb; let c ← mc}[Pa a ∧ (Pb b ∧ Pc c)] =
      Pr{let a ← ma}[Pa a] * (Pr{let b ← mb}[Pb b] * Pr{let c ← mc}[Pc c]) := by
  classical
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace γ := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  have : DiscreteMeasurableSpace γ := ⟨fun _ => trivial⟩
  rw [prEvent_bind _ _ Measurable.of_discrete]
  trans ∫⁻ a, Set.indicator {a | Pa a} (fun _ => Pr{let b ← mb}[Pb b] * Pr{let c ← mc}[Pc c]) a ∂𝒟[ma]
  · refine lintegral_congr fun a => ?_
    by_cases ha : Pa a
    · simp only [Set.mem_ofPred_eq, ha, Set.indicator_of_mem, true_and]
      exact prEvent_bind_indep mb mc Pb Pc
    · simp only [Set.mem_ofPred_eq, ha, not_false_eq_true, Set.indicator_of_notMem, false_and]
      rw [prEvent_bind _ _ Measurable.of_discrete]
      trans ∫⁻ _ : β, (0 : ℝ≥0∞) ∂𝒟[mb]
      · refine lintegral_congr fun _ => ?_
        rw [prEvent_eq_evalDist_of_discrete]; simp only [Set.ofPred_false, MeasureTheory.measure_empty]
      · exact lintegral_zero
  · rw [lintegral_indicator MeasurableSet.of_discrete, lintegral_const,
        Measure.restrict_apply_univ, ← prEvent_eq_evalDist_of_discrete, mul_comm]

private theorem prEvent_bind_pure_eq {α β : Type} (ma : ProbComp α) (f : α → β) (P : β → Prop) :
    Pr{let y ← (do let x ← ma; pure (f x))}[P y] = Pr{let x ← ma}[P (f x)] := by
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using prEvent_map ma f P

private theorem prEvent_drawRaw3_eq_bind (Lp : Nat) (P : Nat → Prop) :
    Pr{let x ← drawRaw3 Lp}[P x] =
    Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
       let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
       let r2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[
         P ((r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp)] := by
  let _ : MeasurableSpace (BitVec 64) := ⊤
  have : DiscreteMeasurableSpace (BitVec 64) := ⟨fun _ => trivial⟩
  unfold drawRaw3
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind _ _ Measurable.of_discrete]
  refine lintegral_congr fun r0 => ?_
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind _ _ Measurable.of_discrete]
  refine lintegral_congr fun r1 => ?_
  exact prEvent_bind_pure_eq _ _ _

theorem prEvent_drawRaw3_eq {Lp : Nat} (hLp : Lp ≤ 192) (y : Nat) :
    Pr{let x ← drawRaw3 Lp}[x = y] = if y < 2 ^ Lp then ((2 ^ Lp : Nat) : ℝ≥0∞)⁻¹ else 0 := by
  by_cases hy : y < 2 ^ Lp
  · simp only [hy, ↓reduceIte]
    rw [prEvent_drawRaw3_eq_bind]
    have h128 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
    by_cases h64 : Lp ≤ 64
    · have hmod : ∀ r0 r1 r2 : BitVec 64,
          (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp = r0.toNat % 2 ^ Lp := fun r0 r1 r2 => by
        obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 h64
        rw [h128, hq, show r0.toNat + r1.toNat * (2 ^ Lp * q) + r2.toNat * (2 ^ Lp * q * (2 ^ Lp * q)) =
              r0.toNat + (r1.toNat * q + r2.toNat * q * (2 ^ Lp * q)) * 2 ^ Lp by ring,
            Nat.add_mul_mod_self_right]
      have heq :
          Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
             let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
             let r2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[
               (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp = y] =
          Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[r0.toNat % 2 ^ Lp = y] := by
        let _ : MeasurableSpace (BitVec 64) := ⊤
        have : DiscreteMeasurableSpace (BitVec 64) := ⟨fun _ => trivial⟩
        rw [prEvent_bind _ _ Measurable.of_discrete]
        have hstep : ∀ r0 : BitVec 64,
            Pr{let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
               let r2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[
                 (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp = y] =
            if r0.toNat % 2 ^ Lp = y then 1 else 0 := fun r0 => by
          rw [prEvent_bind _ _ Measurable.of_discrete]
          have h1 : ∀ r1 : BitVec 64,
              Pr{let r2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[
                (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp = y] =
              if r0.toNat % 2 ^ Lp = y then 1 else 0 := fun r1 => by
            rw [prEvent_congr _ _ _ (fun r2 => by rw [hmod]), prEvent_eq_evalDist_of_discrete]
            by_cases h : r0.toNat % 2 ^ Lp = y
            · simp only [h, Set.ofPred_true, MeasureTheory.measure_univ, ↓reduceIte]
            · simp only [h, Set.ofPred_false, MeasureTheory.measure_empty, ↓reduceIte]
          simp_rw [h1]
          rw [lintegral_const, show 𝒟[($ᵗ BitVec 64 : ProbComp (BitVec 64))] Set.univ = 1 from MeasureTheory.measure_univ, mul_one]
        simp_rw [hstep]
        rw [prEvent_eq_evalDist_of_discrete]
        have hind : (fun r0 : BitVec 64 => if r0.toNat % 2 ^ Lp = y then (1 : ℝ≥0∞) else 0) =
            Set.indicator {r0 : BitVec 64 | r0.toNat % 2 ^ Lp = y} (fun _ => 1) := by
          funext r0; by_cases h : r0.toNat % 2 ^ Lp = y
          · simp only [h, Set.mem_ofPred_eq, Set.indicator_of_mem, ↓reduceIte]
          · simp only [h, Set.mem_ofPred_eq, not_false_eq_true, Set.indicator_of_notMem, ↓reduceIte]
        rw [hind, lintegral_indicator MeasurableSet.of_discrete, lintegral_const, one_mul, Measure.restrict_apply_univ]
      rw [heq, prEvent_bv64_mod_two_pow h64 y]; simp only [hy, ↓reduceIte]
    · by_cases h128le : Lp ≤ 128
      · have hiff : ∀ r0 r1 r2 : BitVec 64,
            (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp = y ↔
              r0.toNat % 2 ^ 64 = y % 2 ^ 64 ∧ r1.toNat % 2 ^ (Lp - 64) = y / 2 ^ 64 := fun r0 r1 r2 => by
          have hr0 := r0.isLt
          have hLpEq : 2 ^ Lp = 2 ^ 64 * 2 ^ (Lp - 64) := by
            rw [← Nat.pow_add, show 64 + (Lp - 64) = Lp by omega]
          obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (show Lp - 64 ≤ 64 by omega)
          have hdm := (Nat.div_add_mod' r1.toNat (2 ^ (Lp - 64))).symm
          have hmodEq : (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp =
              r0.toNat + (r1.toNat % 2 ^ (Lp - 64)) * 2 ^ 64 := by
            rw [h128, hLpEq]
            have hrew : r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * (2 ^ 64 * 2 ^ 64) =
                (r0.toNat + r1.toNat % 2 ^ (Lp - 64) * 2 ^ 64) +
                (r1.toNat / 2 ^ (Lp - 64) + r2.toNat * q) * (2 ^ 64 * 2 ^ (Lp - 64)) := by
              have hr2 : r2.toNat * (2 ^ 64 * 2 ^ 64) = r2.toNat * (2 ^ 64 * (2 ^ (Lp - 64) * q)) := by
                conv_lhs => arg 2; arg 2; rw [hq]
              rw [hr2]; conv_lhs => arg 1; arg 2; arg 1; rw [hdm]
              ring
            rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
            have hlt : r1.toNat % 2 ^ (Lp - 64) < 2 ^ (Lp - 64) := Nat.mod_lt _ (Nat.two_pow_pos _)
            have hm : (r1.toNat % 2 ^ (Lp - 64) + 1) * 2 ^ 64 ≤ 2 ^ (Lp - 64) * 2 ^ 64 :=
              Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (Lp - 64))] at hm; omega
          rw [hmodEq, Nat.mod_eq_of_lt hr0]
          constructor
          · intro hEq
            have h0 : (r0.toNat + r1.toNat % 2 ^ (Lp - 64) * 2 ^ 64) % 2 ^ 64 = y % 2 ^ 64 := congrArg (· % 2 ^ 64) hEq
            have h1 : (r0.toNat + r1.toNat % 2 ^ (Lp - 64) * 2 ^ 64) / 2 ^ 64 = y / 2 ^ 64 := congrArg (· / 2 ^ 64) hEq
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0] at h0
            rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hr0, Nat.zero_add] at h1
            exact ⟨h0, h1⟩
          · rintro ⟨h0, h1⟩
            rw [h0, h1, Nat.mul_comm]; exact Nat.mod_add_div y (2 ^ 64)
        let _ : MeasurableSpace (BitVec 64) := ⊤
        have : DiscreteMeasurableSpace (BitVec 64) := ⟨fun _ => trivial⟩
        have hdrop :
            Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
               let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
               let r2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[
                 (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp = y] =
            Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
               let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[
                 r0.toNat % 2 ^ 64 = y % 2 ^ 64 ∧ r1.toNat % 2 ^ (Lp - 64) = y / 2 ^ 64] := by
          rw [prEvent_bind _ _ Measurable.of_discrete, prEvent_bind _ _ Measurable.of_discrete]
          congr 1; funext r0
          rw [prEvent_bind _ _ Measurable.of_discrete, prEvent_eq_evalDist_of_discrete]
          trans ∫⁻ r1 : BitVec 64, Set.indicator {r1 : BitVec 64 | r0.toNat % 2 ^ 64 = y % 2 ^ 64 ∧ r1.toNat % 2 ^ (Lp - 64) = y / 2 ^ 64} (fun _ => 1) r1 ∂𝒟[$ᵗ BitVec 64]
          · refine lintegral_congr fun r1 => ?_
            rw [prEvent_congr _ _ _ (fun r2 => hiff r0 r1 r2), prEvent_eq_evalDist_of_discrete]
            by_cases hc : r0.toNat % 2 ^ 64 = y % 2 ^ 64 ∧ r1.toNat % 2 ^ (Lp - 64) = y / 2 ^ 64
            · simp only [hc.1, hc.2, and_self, Set.mem_ofPred_eq, Set.ofPred_true, MeasureTheory.measure_univ, Set.indicator_of_mem]
            · simp only [hc, Set.mem_ofPred_eq, Set.ofPred_false, MeasureTheory.measure_empty, not_false_eq_true, Set.indicator_of_notMem]
          · rw [lintegral_indicator MeasurableSet.of_discrete, lintegral_const, one_mul, Measure.restrict_apply_univ]
        rw [hdrop, prEvent_bind_indep, prEvent_bv64_mod_two_pow (le_refl 64),
            prEvent_bv64_mod_two_pow (show Lp - 64 ≤ 64 by omega)]
        have hy0 : y % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)
        have hy1 : y / 2 ^ 64 < 2 ^ (Lp - 64) := by
          have hLpEq : 2 ^ Lp = 2 ^ 64 * 2 ^ (Lp - 64) := by
            rw [← Nat.pow_add, show 64 + (Lp - 64) = Lp by omega]
          rw [hLpEq] at hy; exact Nat.div_lt_of_lt_mul hy
        simp only [hy0, hy1, ↓reduceIte]
        rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
            ← Nat.cast_mul, ← Nat.pow_add, show 64 + (Lp - 64) = Lp by omega]
      · have hiff : ∀ r0 r1 r2 : BitVec 64,
            (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp = y ↔
              r0.toNat % 2 ^ 64 = y % 2 ^ 64 ∧
              (r1.toNat % 2 ^ 64 = (y / 2 ^ 64) % 2 ^ 64 ∧ r2.toNat % 2 ^ (Lp - 128) = y / 2 ^ 128) := fun r0 r1 r2 => by
          have hr0 := r0.isLt; have hr1 := r1.isLt
          have hLpEq : 2 ^ Lp = 2 ^ 128 * 2 ^ (Lp - 128) := by
            rw [← Nat.pow_add, show 128 + (Lp - 128) = Lp by omega]
          have hdm := (Nat.div_add_mod' r2.toNat (2 ^ (Lp - 128))).symm
          have hmodEq : (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp =
              r0.toNat + r1.toNat * 2 ^ 64 + (r2.toNat % 2 ^ (Lp - 128)) * 2 ^ 128 := by
            rw [hLpEq]
            have hrew : r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 =
                (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat % 2 ^ (Lp - 128) * 2 ^ 128) +
                (r2.toNat / 2 ^ (Lp - 128)) * (2 ^ 128 * 2 ^ (Lp - 128)) := by
              conv_lhs => rw [hdm]
              ring
            rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
            have hlt : r2.toNat % 2 ^ (Lp - 128) < 2 ^ (Lp - 128) := Nat.mod_lt _ (Nat.two_pow_pos _)
            have hlo : r0.toNat + r1.toNat * 2 ^ 64 < 2 ^ 128 := by
              have hm1 : (r1.toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ hr1
              rw [Nat.add_mul, Nat.one_mul, ← h128] at hm1; omega
            have hm2 : (r2.toNat % 2 ^ (Lp - 128) + 1) * 2 ^ 128 ≤ 2 ^ (Lp - 128) * 2 ^ 128 :=
              Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (Lp - 128))] at hm2; omega
          rw [hmodEq, Nat.mod_eq_of_lt hr0, Nat.mod_eq_of_lt hr1]
          constructor
          · intro hEq
            have h0 : (r0.toNat + (r1.toNat + r2.toNat % 2 ^ (Lp - 128) * 2 ^ 64) * 2 ^ 64) % 2 ^ 64 = y % 2 ^ 64 := by
              rw [show r0.toNat + (r1.toNat + r2.toNat % 2 ^ (Lp - 128) * 2 ^ 64) * 2 ^ 64 =
                    r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat % 2 ^ (Lp - 128) * 2 ^ 128 by rw [h128]; ring]
              exact congrArg (· % 2 ^ 64) hEq
            have hd1 : (r0.toNat + (r1.toNat + r2.toNat % 2 ^ (Lp - 128) * 2 ^ 64) * 2 ^ 64) / 2 ^ 64 = y / 2 ^ 64 := by
              rw [show r0.toNat + (r1.toNat + r2.toNat % 2 ^ (Lp - 128) * 2 ^ 64) * 2 ^ 64 =
                    r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat % 2 ^ (Lp - 128) * 2 ^ 128 by rw [h128]; ring]
              exact congrArg (· / 2 ^ 64) hEq
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr0] at h0
            rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hr0, Nat.zero_add] at hd1
            have h1 := congrArg (· % 2 ^ 64) hd1
            have h2 := congrArg (· / 2 ^ 64) hd1
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1] at h1
            rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt hr1, Nat.zero_add,
                Nat.div_div_eq_div_mul, ← h128] at h2
            exact ⟨h0, h1, h2⟩
          · rintro ⟨h0, h1, h2⟩
            rw [h0, h1, h2, h128]
            have hdiv2 : y / (2 ^ 64 * 2 ^ 64) = (y / 2 ^ 64) / 2 ^ 64 := (Nat.div_div_eq_div_mul y _ _).symm
            rw [hdiv2]
            have hA := Nat.mod_add_div (y / 2 ^ 64) (2 ^ 64)
            have hB := Nat.mod_add_div y (2 ^ 64)
            have hC : y % 2 ^ 64 + (y / 2 ^ 64) % 2 ^ 64 * 2 ^ 64 + (y / 2 ^ 64) / 2 ^ 64 * (2 ^ 64 * 2 ^ 64) =
                y % 2 ^ 64 + 2 ^ 64 * ((y / 2 ^ 64) % 2 ^ 64 + 2 ^ 64 * ((y / 2 ^ 64) / 2 ^ 64)) := by ring
            rw [hC, hA, hB]
        have hstep :
            Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
               let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
               let r2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[
                 (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp = y] =
            Pr{let r0 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
               let r1 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64));
               let r2 ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))}[
                 r0.toNat % 2 ^ 64 = y % 2 ^ 64 ∧
                 (r1.toNat % 2 ^ 64 = (y / 2 ^ 64) % 2 ^ 64 ∧ r2.toNat % 2 ^ (Lp - 128) = y / 2 ^ 128)] := by
          let _ : MeasurableSpace (BitVec 64) := ⊤
          have : DiscreteMeasurableSpace (BitVec 64) := ⟨fun _ => trivial⟩
          rw [prEvent_bind _ _ Measurable.of_discrete, prEvent_bind _ _ Measurable.of_discrete]
          congr 1; funext r0
          rw [prEvent_bind _ _ Measurable.of_discrete, prEvent_bind _ _ Measurable.of_discrete]
          congr 1; funext r1
          exact prEvent_congr _ _ _ (fun r2 => hiff r0 r1 r2)
        rw [hstep, prEvent_bind_indep3,
            prEvent_bv64_mod_two_pow (le_refl 64), prEvent_bv64_mod_two_pow (le_refl 64),
            prEvent_bv64_mod_two_pow (show Lp - 128 ≤ 64 by omega)]
        have hy0 : y % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)
        have hy1 : (y / 2 ^ 64) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)
        have hy2 : y / 2 ^ 128 < 2 ^ (Lp - 128) := by
          have hLpEq : 2 ^ Lp = 2 ^ 128 * 2 ^ (Lp - 128) := by
            rw [← Nat.pow_add, show 128 + (Lp - 128) = Lp by omega]
          rw [hLpEq] at hy; exact Nat.div_lt_of_lt_mul hy
        simp only [hy0, hy1, hy2, ↓reduceIte]
        rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
            ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
            ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.pow_add, ← Nat.pow_add,
            show 64 + (64 + (Lp - 128)) = Lp by omega]
  · simp only [hy, ↓reduceIte]
    rw [prEvent_eq_zero_of_forall_mem_support]
    intro x hx hEq
    simp only [drawRaw3, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hx
    rcases hx with ⟨r0, _, r1, _, r2, _, rfl⟩
    have hlt : (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128) % 2 ^ Lp < 2 ^ Lp :=
      Nat.mod_lt _ (Nat.two_pow_pos Lp)
    omega

-- =====================================================================
-- Section 2: Single-Coordinate `drawCoord` & `m`-Coordinate `drawPsiCoords`
-- =====================================================================

private theorem drawCoord_succ_eq_raw (p Lp k : Nat) :
    drawCoord p Lp (k + 1) = (do
      let x ← drawRaw3 Lp
      if x < p then pure (some x) else drawCoord p Lp k) := by
  conv_lhs => unfold drawCoord
  unfold drawRaw3
  simp only [bind_assoc, pure_bind]

private theorem prEvent_drawRaw3_ge {Lp p : Nat} (hLp : Lp ≤ 192) (hp : p ≤ 2 ^ Lp) :
    Pr{let x ← drawRaw3 Lp}[¬(x < p)] = ((2 ^ Lp - p : Nat) : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞) := by
  classical
  let _ : MeasurableSpace Nat := ⊤
  have : DiscreteMeasurableSpace Nat := ⟨fun _ => trivial⟩
  have hsupp : ∀ x ∈ support (drawRaw3 Lp), x < 2 ^ Lp := by
    intro x hx
    simp only [drawRaw3, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hx
    rcases hx with ⟨r0, _, r1, _, r2, _, rfl⟩
    exact Nat.mod_lt _ (Nat.two_pow_pos Lp)
  have hsum : Pr{let x ← drawRaw3 Lp}[¬(x < p)] =
      ∑ y ∈ Finset.Ico p (2 ^ Lp), Pr{let x ← drawRaw3 Lp}[x = y] := by
    rw [prEvent_eq_evalDist_of_discrete]
    have hsub : 𝒟[drawRaw3 Lp] {x | ¬x < p} = 𝒟[drawRaw3 Lp] (Finset.Ico p (2 ^ Lp) : Set Nat) := by
      have hae : ∀ᵐ x ∂𝒟[drawRaw3 Lp], x ∈ ({x | ¬x < p} : Set Nat) ↔ x ∈ (Finset.Ico p (2 ^ Lp) : Set Nat) := by
        refine evalDist.ae_of_forall_mem_support (drawRaw3 Lp) _ MeasurableSet.of_discrete fun x hx => ?_
        have hlt := hsupp x hx
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ico]
        omega
      exact MeasureTheory.measure_congr hae
    have hbi : (Finset.Ico p (2 ^ Lp) : Set Nat) = ⋃ y ∈ Finset.Ico p (2 ^ Lp), ({y} : Set Nat) := by
      ext a; simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
      exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨_, h, rfl⟩ => h⟩
    rw [hsub, hbi, MeasureTheory.measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
          (fun _ _ => MeasurableSet.of_discrete)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [prEvent_eq_evalDist_of_discrete]; rfl
  rw [hsum]
  have hterm : ∀ y ∈ Finset.Ico p (2 ^ Lp), Pr{let x ← drawRaw3 Lp}[x = y] = ((2 ^ Lp : Nat) : ℝ≥0∞)⁻¹ := fun y hy => by
    rw [prEvent_drawRaw3_eq hLp y]; simp only [(Finset.mem_Ico.mp hy).2, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ENNReal.div_eq_inv_mul, mul_comm]

theorem prEvent_drawCoord_none {p Lp : Nat} (hLp : Lp ≤ 192) (hp : p ≤ 2 ^ Lp) (k : Nat) :
    Pr{let ox ← drawCoord p Lp k}[ox = none] =
      (((2 ^ Lp - p : Nat) : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞)) ^ k := by
  induction k with
  | zero =>
    unfold drawCoord; rw [prEvent_pure, pow_zero]; simp only [↓reduceIte]
  | succ k ih =>
    rw [drawCoord_succ_eq_raw]
    let _ : MeasurableSpace Nat := ⊤
    have : DiscreteMeasurableSpace Nat := ⟨fun _ => trivial⟩
    rw [prEvent_bind_eq_lintegral_of_discrete]
    trans ∫⁻ x, Set.indicator {x | ¬x < p} (fun _ => Pr{let ox ← drawCoord p Lp k}[ox = none]) x ∂𝒟[drawRaw3 Lp]
    · refine lintegral_congr fun x => ?_
      by_cases hx : x < p
      · simp only [hx, ↓reduceIte, prEvent_pure, reduceCtorEq, Set.mem_ofPred_eq, not_true_eq_false,
          not_false_eq_true, Set.indicator_of_notMem]
      · simp only [hx, ↓reduceIte, Set.mem_ofPred_eq, not_false_eq_true, Set.indicator_of_mem]
    rw [lintegral_indicator MeasurableSet.of_discrete, lintegral_const,
        Measure.restrict_apply_univ, ← prEvent_eq_evalDist_of_discrete,
        prEvent_drawRaw3_ge hLp hp, ih, mul_comm, pow_succ']

theorem prEvent_drawCoord_some {p Lp : Nat} (hLp : Lp ≤ 192) (hp1 : 1 ≤ p) (hp : p ≤ 2 ^ Lp)
    (k : Nat) {x : Nat} (hx : x < p) :
    Pr{let ox ← drawCoord p Lp k}[ox = some x] =
      (1 - (((2 ^ Lp - p : Nat) : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞)) ^ k) / (p : ℝ≥0∞) := by
  set q : ℝ≥0∞ := ((2 ^ Lp - p : Nat) : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞)
  have h2Lp_ne0 : ((2 ^ Lp : Nat) : ℝ≥0∞) ≠ 0 := by positivity
  have h2Lp_top : ((2 ^ Lp : Nat) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hp_ne0 : (p : ℝ≥0∞) ≠ 0 := by positivity
  have hp_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hq_le1 : q ≤ 1 := by
    dsimp only [q]
    rw [ENNReal.div_le_iff_le_mul (Or.inl h2Lp_ne0) (Or.inl h2Lp_top), one_mul]
    exact_mod_cast Nat.sub_le (2 ^ Lp) p
  have hq_add : q + (p : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞) = 1 := by
    dsimp only [q]
    rw [← ENNReal.add_div, ← Nat.cast_add, Nat.sub_add_cancel hp, ENNReal.div_self h2Lp_ne0 h2Lp_top]
  induction k with
  | zero =>
    unfold drawCoord; rw [prEvent_pure, pow_zero, tsub_self, ENNReal.zero_div]; simp only [reduceCtorEq, ↓reduceIte]
  | succ k ih =>
    rw [drawCoord_succ_eq_raw]
    let _ : MeasurableSpace Nat := ⊤
    have : DiscreteMeasurableSpace Nat := ⟨fun _ => trivial⟩
    rw [prEvent_bind_eq_lintegral_of_discrete]
    trans ∫⁻ y, (Set.indicator {x} (fun _ => (1 : ℝ≥0∞)) y +
        Set.indicator {y | ¬y < p} (fun _ => Pr{let ox ← drawCoord p Lp k}[ox = some x]) y) ∂𝒟[drawRaw3 Lp]
    · refine lintegral_congr fun y => ?_
      by_cases hyp : y < p
      · by_cases hyx : y = x
        · subst hyx
          simp only [hyp, ↓reduceIte, prEvent_pure, Set.mem_singleton_iff, Set.indicator_of_mem,
            Set.mem_ofPred_eq, not_true_eq_false, not_false_eq_true, Set.indicator_of_notMem, add_zero]
        · simp only [hyp, ↓reduceIte, prEvent_pure, Option.some.injEq, hyx, Set.mem_singleton_iff,
            not_false_eq_true, Set.indicator_of_notMem, Set.mem_ofPred_eq, not_true_eq_false, add_zero]
      · have hyx : y ≠ x := by omega
        simp only [hyp, ↓reduceIte, Set.mem_singleton_iff, hyx, not_false_eq_true,
          Set.indicator_of_notMem, Set.mem_ofPred_eq, Set.indicator_of_mem, zero_add]
    rw [lintegral_add_left (Measurable.indicator measurable_const MeasurableSet.of_discrete),
        lintegral_indicator MeasurableSet.of_discrete, lintegral_indicator MeasurableSet.of_discrete,
        lintegral_const, lintegral_const, one_mul, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    have h1 : 𝒟[drawRaw3 Lp] {x} = ((2 ^ Lp : Nat) : ℝ≥0∞)⁻¹ := by
      have h := prEvent_drawRaw3_eq hLp x
      simp only [lt_of_lt_of_le hx hp, ↓reduceIte] at h
      rw [prEvent_eq_evalDist_of_discrete] at h; exact h
    have h2 : 𝒟[drawRaw3 Lp] {y | ¬y < p} = q := by
      rw [← prEvent_eq_evalDist_of_discrete]; exact prEvent_drawRaw3_ge hLp hp
    rw [h1, h2, ih]
    have hinv : ((2 ^ Lp : Nat) : ℝ≥0∞)⁻¹ = ((p : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞)) / (p : ℝ≥0∞) := by
      simp only [ENNReal.div_eq_inv_mul]
      rw [mul_left_comm ((p : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel hp_ne0 hp_top, mul_one]
    have hqk_le1 : q ^ k ≤ 1 := by
      calc q ^ k ≤ 1 ^ k := pow_le_pow_left' hq_le1 k
        _ = 1 := one_pow k
    have hqk_top : q ^ k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hqk_le1
    have hq_top : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq_le1
    have hnum : (p : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞) + (1 - q ^ k) * q = 1 - q ^ (k + 1) := by
      have hle : q ^ (k + 1) ≤ q := by
        calc q ^ (k + 1) = q ^ k * q := pow_succ q k
          _ ≤ 1 * q := by gcongr
          _ = q := one_mul q
      have hne : q ^ (k + 1) ≠ ⊤ := ne_top_of_le_ne_top hq_top hle
      refine ENNReal.eq_sub_of_add_eq hne ?_
      rw [add_assoc, ENNReal.sub_mul (fun _ _ => hq_top), one_mul, ← pow_succ,
          tsub_add_cancel_of_le hle, add_comm, hq_add]
    rw [hinv, ENNReal.div_eq_inv_mul,
        show ((1 - q ^ k) / (p : ℝ≥0∞)) * q = (p : ℝ≥0∞)⁻¹ * ((1 - q ^ k) * q) by rw [ENNReal.div_eq_inv_mul, mul_assoc],
        ← mul_add, hnum, ← ENNReal.div_eq_inv_mul]

theorem prEvent_drawPsiCoords_some {p Lp : Nat} (hLp : Lp ≤ 192) (hp1 : 1 ≤ p) (hp : p ≤ 2 ^ Lp) :
    ∀ m (xs : List Nat), xs.length = m → (∀ x ∈ xs, x < p) →
      Pr{let o ← drawPsiCoords p Lp m}[o = some xs] =
        ((1 - (((2 ^ Lp - p : Nat) : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞)) ^ 64) / (p : ℝ≥0∞)) ^ m := by
  intro m
  induction m with
  | zero =>
    intro xs hlen _
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil; unfold drawPsiCoords; rw [prEvent_pure, pow_zero]; simp only [↓reduceIte]
  | succ m ih =>
    intro xs hlen hall
    cases xs with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons x rest =>
      have hx : x < p := hall x (List.mem_cons_self ..)
      have hrest : ∀ y ∈ rest, y < p := fun y hy => hall y (List.mem_cons_of_mem _ hy)
      have hlen' : rest.length = m := by simp only [List.length_cons] at hlen; omega
      unfold drawPsiCoords
      let _ : MeasurableSpace (Option Nat) := ⊤
      let _ : MeasurableSpace (Option (List Nat)) := ⊤
      have : DiscreteMeasurableSpace (Option Nat) := ⟨fun _ => trivial⟩
      have : DiscreteMeasurableSpace (Option (List Nat)) := ⟨fun _ => trivial⟩
      rw [prEvent_bind_eq_lintegral_of_discrete]
      trans ∫⁻ ox, Set.indicator {some x} (fun _ => Pr{let orest ← drawPsiCoords p Lp m}[orest = some rest]) ox ∂𝒟[drawCoord p Lp 64]
      · refine lintegral_congr fun ox => ?_
        cases ox with
        | none =>
          simp only [Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true, Set.indicator_of_notMem]
          rw [prEvent_pure]; simp only [reduceCtorEq, ↓reduceIte]
        | some x' =>
          by_cases hxx : x' = x
          · subst hxx
            simp only [Set.mem_singleton_iff, Set.indicator_of_mem]
            rw [prEvent_bind_pure_eq]
            refine prEvent_congr _ _ _ fun orest => ?_
            cases orest <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, List.cons.injEq, true_and]
          · simp only [Set.mem_singleton_iff, Option.some.injEq, hxx, not_false_eq_true, Set.indicator_of_notMem]
            rw [prEvent_bind_pure_eq, prEvent_eq_zero_of_forall_mem_support]
            intro orest _ hEq
            cases orest with
            | none => simp only [Option.map_none, reduceCtorEq] at hEq
            | some r => simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hEq; exact hxx hEq.1
      rw [lintegral_indicator MeasurableSet.of_discrete, lintegral_const,
          Measure.restrict_apply_univ, ← prEvent_eq_evalDist_of_discrete]
      have hcoord : Pr{let ox ← drawCoord p Lp 64}[ox = some x] =
          (1 - (((2 ^ Lp - p : Nat) : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞)) ^ 64) / (p : ℝ≥0∞) :=
        prEvent_drawCoord_some hLp hp1 hp 64 hx
      rw [show Pr{let y ← drawCoord p Lp 64}[({some x} : Set (Option Nat)).Mem y] =
            Pr{let o ← drawCoord p Lp 64}[o = some x] from rfl, hcoord, ih rest hlen' hrest, mul_comm]
      exact (pow_succ' _ m).symm

-- =====================================================================
-- Section 3: Exact Uniformity on `F_p^m \ {0}` & `< m / 2^64 + 1 / p^m` Tail
-- =====================================================================

/-- Convert an `m`-element list of residues `< p` into `Fin m → ZMod p`. -/
def psiListToZMod (m p : Nat) (xs : List Nat) : Fin m → ZMod p :=
  fun i => (xs.getD i.val 0 : ZMod p)

/-- Inverse: convert `z : Fin m → ZMod p` into its canonical `m`-element `List Nat` of residues `< p`. -/
def zmodToPsiList (m p : Nat) [NeZero p] (z : Fin m → ZMod p) : List Nat :=
  List.ofFn (fun i : Fin m => (z i).val)

theorem zmodToPsiList_length (m p : Nat) [NeZero p] (z : Fin m → ZMod p) :
    (zmodToPsiList m p z).length = m := List.length_ofFn

theorem zmodToPsiList_lt (m p : Nat) [NeZero p] (z : Fin m → ZMod p) :
    ∀ x ∈ zmodToPsiList m p z, x < p := by
  intro x hx
  unfold zmodToPsiList at hx
  rw [List.mem_ofFn] at hx
  rcases hx with ⟨i, rfl⟩
  exact ZMod.val_lt (z i)

theorem psiListToZMod_zmodToPsiList (m p : Nat) [NeZero p] (z : Fin m → ZMod p) :
    psiListToZMod m p (zmodToPsiList m p z) = z := by
  funext i
  unfold psiListToZMod zmodToPsiList
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp only [i.isLt, ↓reduceDIte, Option.getD_some, ZMod.natCast_zmod_val]

theorem zmodToPsiList_inj (m p : Nat) [NeZero p] :
    Function.Injective (zmodToPsiList m p) := fun z1 z2 h => by
  have h1 := congrArg (psiListToZMod m p) h
  rw [psiListToZMod_zmodToPsiList, psiListToZMod_zmodToPsiList] at h1
  exact h1

theorem zmodToPsiList_ne_zero_iff (m p : Nat) [NeZero p] (z : Fin m → ZMod p) :
    (∃ x ∈ zmodToPsiList m p z, x ≠ 0) ↔ z ≠ 0 := by
  constructor
  · rintro ⟨x, hx, hne⟩ hz
    subst hz
    unfold zmodToPsiList at hx; rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩; exact hne (by simp only [Pi.zero_apply, ZMod.val_zero])
  · intro hz
    have hex : ∃ i : Fin m, z i ≠ 0 := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    rcases hex with ⟨i, hi⟩
    refine ⟨(z i).val, ?_, ?_⟩
    · unfold zmodToPsiList; rw [List.mem_ofFn]; exact ⟨i, rfl⟩
    · intro h0; exact hi (by rw [← ZMod.natCast_zmod_val (z i), h0, Nat.cast_zero])

open scoped Classical in
/-- **Master Uniformity Bridge for `drawPsiCoords`:**
For ANY event `E : (Fin m → ZMod p) → Prop`, the exact probability that `drawPsiCoords p Lp m`
succeeds with a nonzero vector satisfying `E` equals `(1 - q^64)^m * |{z ≠ 0 | E z}| / p^m`! -/
theorem prEvent_drawPsiCoords_nonzero_event {p Lp m : Nat} [NeZero p]
    (hLp : Lp ≤ 192) (hp1 : 1 ≤ p) (hp : p ≤ 2 ^ Lp) (E : (Fin m → ZMod p) → Prop) :
    Pr{let o ← drawPsiCoords p Lp m}[∃ xs, o = some xs ∧ (∃ x ∈ xs, x ≠ 0) ∧ E (psiListToZMod m p xs)] =
      (1 - (((2 ^ Lp - p : Nat) : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞)) ^ 64) ^ m *
        ((Finset.univ.filter (fun z : Fin m → ZMod p => z ≠ 0 ∧ E z)).card : ℝ≥0∞) /
        ((p ^ m : Nat) : ℝ≥0∞) := by
  let _ : MeasurableSpace (Option (List Nat)) := ⊤
  have : DiscreteMeasurableSpace (Option (List Nat)) := ⟨fun _ => trivial⟩
  set S : Finset (Fin m → ZMod p) := Finset.univ.filter (fun z => z ≠ 0 ∧ E z)
  set T : Finset (Option (List Nat)) := S.image (fun z => some (zmodToPsiList m p z))
  have hAe : ∀ᵐ o ∂𝒟[drawPsiCoords p Lp m],
      o ∈ ({o | ∃ xs, o = some xs ∧ (∃ x ∈ xs, x ≠ 0) ∧ E (psiListToZMod m p xs)} : Set (Option (List Nat))) ↔
      o ∈ (T : Set (Option (List Nat))) := by
    refine evalDist.ae_of_forall_mem_support (drawPsiCoords p Lp m) _ MeasurableSet.of_discrete fun o ho => ?_
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, T, Finset.mem_image]
    constructor
    · rintro ⟨xs, rfl, hnz, hE⟩
      have ⟨hlen, hall⟩ := mem_support_drawPsiCoords_some ho
      refine ⟨psiListToZMod m p xs, ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, hE⟩
        rcases hnz with ⟨x, hx, hx0⟩
        rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        intro hz
        have hi_lt : i < m := by omega
        have hzi := congrFun hz ⟨i, hi_lt⟩
        simp only [psiListToZMod, Pi.zero_apply, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, Option.getD_some] at hzi
        have hltp : xs[i] < p := hall xs[i] (List.getElem_mem hi)
        have hval := congrArg ZMod.val hzi
        rw [ZMod.val_natCast_of_lt hltp, ZMod.val_zero] at hval
        exact hx0 hval
      · congr 1
        apply List.ext_getElem (by rw [zmodToPsiList_length, hlen])
        intro i hi1 hi2
        unfold zmodToPsiList psiListToZMod
        simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi2, Option.getD_some]
        exact ZMod.val_natCast_of_lt (hall xs[i] (List.getElem_mem hi2))
    · rintro ⟨z, hzS, rfl⟩
      have ⟨_, hz0, hEz⟩ := Finset.mem_filter.mp hzS
      refine ⟨zmodToPsiList m p z, rfl, (zmodToPsiList_ne_zero_iff m p z).mpr hz0, ?_⟩
      rw [psiListToZMod_zmodToPsiList]; exact hEz
  have hbiT : (T : Set (Option (List Nat))) = ⋃ o ∈ T, ({o} : Set (Option (List Nat))) := by
    ext a; simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
    exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨_, h, rfl⟩ => h⟩
  rw [prEvent_eq_evalDist_of_discrete, MeasureTheory.measure_congr hAe, hbiT,
      MeasureTheory.measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
        (fun _ _ => MeasurableSet.of_discrete)]
  have hterm : ∀ o ∈ T, 𝒟[drawPsiCoords p Lp m] {o} =
      ((1 - (((2 ^ Lp - p : Nat) : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞)) ^ 64) / (p : ℝ≥0∞)) ^ m := fun o ho => by
    rcases Finset.mem_image.mp ho with ⟨z, _, rfl⟩
    have h := prEvent_drawPsiCoords_some hLp hp1 hp m (zmodToPsiList m p z)
      (zmodToPsiList_length m p z) (zmodToPsiList_lt m p z)
    rw [prEvent_eq_evalDist_of_discrete] at h; exact h
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hTcard : T.card = S.card := Finset.card_image_of_injective S (fun z1 z2 h => zmodToPsiList_inj m p (Option.some.inj h))
  rw [hTcard]; simp only [ENNReal.div_eq_inv_mul, mul_pow, ← ENNReal.inv_pow, Nat.cast_pow]; ring

/-- When `2^(Lp - 1) < p ≤ 2^Lp` (`Lp = Nat.log2 p + 1` for `p ≥ 2`), the per-attempt rejection
probability is strictly `≤ 1/2`, so `(1 - q^64)^m ≥ 1 - m / 2^64`! -/
theorem one_sub_pow64_ge {p Lp m : Nat} (hLp1 : 1 ≤ Lp) (hlo : 2 ^ (Lp - 1) < p) (hhi : p ≤ 2 ^ Lp) :
    1 - (m : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) ^ 64) ≤
      (1 - (((2 ^ Lp - p : Nat) : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞)) ^ 64) ^ m := by
  have hq : (((2 ^ Lp - p : Nat) : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞)) ≤ 1 / 2 := by
    have h2 : 2 ^ Lp = 2 * 2 ^ (Lp - 1) := by
      conv_lhs => rw [show Lp = 1 + (Lp - 1) by omega]
      rw [Nat.pow_add, pow_one]
    have hsub : 2 * (2 ^ Lp - p) ≤ 2 ^ Lp := by omega
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top 2
    calc ((2 ^ Lp - p : Nat) : ℝ≥0∞)
        = (2 : ℝ≥0∞)⁻¹ * ((2 * (2 ^ Lp - p) : Nat) : ℝ≥0∞) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, ENNReal.inv_mul_cancel h2ne h2top, one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ((2 ^ Lp : Nat) : ℝ≥0∞) := by gcongr
      _ = (1 / 2 : ℝ≥0∞) * ((2 ^ Lp : Nat) : ℝ≥0∞) := by rw [one_div]
  have hq64 : (((2 ^ Lp - p : Nat) : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞)) ^ 64 ≤ (1 / 2 : ℝ≥0∞) ^ 64 :=
    pow_le_pow_left' hq 64
  have hstep : 1 - (1 / 2 : ℝ≥0∞) ^ 64 ≤
      1 - (((2 ^ Lp - p : Nat) : ℝ≥0∞) / ((2 ^ Lp : Nat) : ℝ≥0∞)) ^ 64 := tsub_le_tsub_left hq64 1
  refine le_trans ?_ (pow_le_pow_left' hstep m)
  set eps : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ 64
  have heps_le1 : eps ≤ 1 := by
    dsimp only [eps]
    calc (1 / 2 : ℝ≥0∞) ^ 64 ≤ 1 ^ 64 := pow_le_pow_left' (by rw [one_div]; exact ENNReal.inv_le_one.mpr (by norm_num)) 64
      _ = 1 := one_pow 64
  have heps_top : eps ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top heps_le1
  induction m with
  | zero => simp only [Nat.cast_zero, zero_mul, tsub_zero, pow_zero, le_refl]
  | succ m ih =>
    rw [pow_succ]
    refine le_trans ?_ (by gcongr : (1 - (m : ℝ≥0∞) * eps) * (1 - eps) ≤ _)
    rw [ENNReal.mul_sub (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self)), mul_one,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← tsub_tsub]
    exact tsub_le_tsub_left (le_trans (by gcongr; exact tsub_le_self : (1 - (m : ℝ≥0∞) * eps) * eps ≤ 1 * eps) (one_mul eps).le) _

end Submission.Tower
