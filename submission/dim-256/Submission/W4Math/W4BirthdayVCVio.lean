import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.Constructions.Replicate.Basic
import RiscvMachine

/-!
Inlined from `VCVio.OracleComp.Constructions.ReplicateMeasure` (which is not prebuilt in Yukon's
read-only verifier Docker image; its dependencies `Replicate.Basic` and `EvalDist.Measure` ARE).
-/
section ReplicateMeasureInline

open MeasureTheory

namespace OracleComp

theorem evalDist_replicate_succ {ι : Type} {spec : OracleSpec ι} {α : Type}
    [EvalDistSemantics (OracleComp spec)] [LawfulEvalDistSemantics (OracleComp spec)]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace (List α)]
    (oa : OracleComp spec α) (n : ℕ)
    (hcons : ∀ x : α, Measurable (List.cons x)) :
    𝒟[oa.replicate (n + 1)] =
      Measure.bind 𝒟[oa] (fun x => (𝒟[oa.replicate n]).map (List.cons x)) := by
  rw [replicate_succ_bind, evalDist_bind_of_discrete]
  congr 1
  funext x
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    (evalDist_map (oa.replicate n) (hcons x))

theorem evalDist_replicate_apply_univ {ι : Type} {spec : OracleSpec ι} {α : Type}
    [EvalDistSemantics (OracleComp spec)] [LawfulEvalDistSemantics (OracleComp spec)]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace (List α)]
    (oa : OracleComp spec α) (n : ℕ)
    (hcons : ∀ x : α, Measurable (List.cons x)) :
    𝒟[oa.replicate n] Set.univ = (𝒟[oa] Set.univ) ^ n := by
  induction n with
  | zero => simp [replicate, evalDist_pure]
  | succ n ih =>
      rw [evalDist_replicate_succ oa n hcons]
      rw [Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
      simp only [Measure.map_apply (hcons _) MeasurableSet.univ,
        Set.preimage_univ, ih, lintegral_const]
      rw [pow_succ]

@[simp high]
theorem evalDist_replicate_apply_univ_of_discrete
    {ι : Type} {spec : OracleSpec ι} {α : Type}
    [EvalDistSemantics (OracleComp spec)] [LawfulEvalDistSemantics (OracleComp spec)]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace (List α)] [DiscreteMeasurableSpace (List α)]
    (oa : OracleComp spec α) (n : ℕ) :
    𝒟[oa.replicate n] Set.univ = (𝒟[oa] Set.univ) ^ n :=
  evalDist_replicate_apply_univ oa n (fun _ => Measurable.of_discrete)

end OracleComp

end ReplicateMeasureInline

/-!
# Wave-4 Non-Uniform `M · T` Birthday Collision Theorem over `VCVio` `ProbComp`

Proves the 100% worst-case (arbitrary non-uniform cell distribution `f : Z → C`) birthday
collision probability lower bound using pure `ℝ≥0∞` arithmetic (zero `Real.exp`, zero `Real.log`,
zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

  `Pr[¬ HasNonTrivialCollision f tbl qs]`
    `≤ (81 / 128) ^ m + (1 / 2) ^ r + (M * M) / Q + (M * T) / Q`

whenever `4 * m ≤ M`, `2 * |C| ≤ k * m`, `k * r ≤ T`, and `drawZ` has point-mass bound `≤ 1 / Q`.

Also provides `executeRandomized_of_det_prefix` to lift deterministic RV64IM executions
cleanly into `executeRandomized`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.W4.BirthdayVCVio

open scoped BigOperators ENNReal
open OracleSpec OracleComp MeasureTheory ProbabilityTheory

/-! ## Section 1: Pure `ℝ≥0∞` Elementary Tail Inequalities -/

private theorem ennreal_half_add_half : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

private theorem ennreal_half_add_quarter :
    (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = (3 / 4 : ℝ≥0∞) := by
  have h : ((((1 : NNReal) / 2 + (1 : NNReal) / 2 * ((1 : NNReal) / 2) : NNReal)) : ℝ≥0∞) =
      (((3 : NNReal) / 4 : NNReal) : ℝ≥0∞) := by
    congr 1; apply NNReal.coe_injective; push_cast; norm_num
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div (by norm_num : (2 : NNReal) ≠ 0),
    ENNReal.coe_div (by norm_num : (4 : NNReal) ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat] using h

private theorem ennreal_two_mul_three_fourths_pow4 :
    (2 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ 4 = (81 / 128 : ℝ≥0∞) := by
  have h : ((((2 : NNReal) * ((3 : NNReal) / 4) ^ 4 : NNReal)) : ℝ≥0∞) =
      (((81 : NNReal) / 128 : NNReal) : ℝ≥0∞) := by
    congr 1; apply NNReal.coe_injective; push_cast; norm_num
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow,
    ENNReal.coe_div (by norm_num : (4 : NNReal) ≠ 0),
    ENNReal.coe_div (by norm_num : (128 : NNReal) ≠ 0), ENNReal.coe_ofNat] using h

private theorem ennreal_pow_antitone {a : ℝ≥0∞} {m n : Nat} (ha : a ≤ 1) (h : m ≤ n) :
    a ^ n ≤ a ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [pow_add]
  have hd : a ^ d ≤ 1 := by
    induction d with
    | zero => simp
    | succ t iht =>
      rw [pow_succ]
      calc a ^ t * a ≤ 1 * 1 := mul_le_mul' iht ha
        _ = 1 := one_mul 1
  calc a ^ m * a ^ d ≤ a ^ m * 1 := mul_le_mul_right hd _
    _ = a ^ m := mul_one _

/-- `(1 - x) ^ (k * r) ≤ (1 / 2) ^ r` whenever `1 ≤ k * x` (pure Bernoulli, zero `exp`!). -/
theorem ennreal_one_sub_pow_le_half_pow {x : ℝ≥0∞} {k r : Nat}
    (hx : x ≤ 1) (hkx : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) * x) :
    (1 - x) ^ (k * r) ≤ (1 / 2 : ℝ≥0∞) ^ r := by
  have hbase : (1 - x) ^ k ≤ (1 / 2 : ℝ≥0∞) := by
    have hmul : (1 - x) * (1 + x) ≤ 1 := by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp
      · have hxt : x ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
        lift x to NNReal using hxt
        norm_cast at hx ⊢
        change ((1 - x) * (1 + x) : NNReal) ≤ 1
        rw [← NNReal.coe_le_coe]
        push_cast [NNReal.coe_sub hx]
        have hx' : (x : ℝ) ≤ 1 := by exact_mod_cast hx
        have hnonneg : (0 : ℝ) ≤ (x : ℝ) := x.coe_nonneg
        nlinarith
    have hpow : (1 - x) ^ k * (1 + x) ^ k ≤ 1 := by
      rw [← mul_pow]
      exact le_trans (pow_le_pow_left' hmul k) (by simp)
    have hbern_all : ∀ j : Nat, (1 : ℝ≥0∞) + (j : ℝ≥0∞) * x ≤ (1 + x) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
        calc (1 : ℝ≥0∞) + ((m : ℝ≥0∞) * x + x)
            = (1 + (m : ℝ≥0∞) * x) + x := by rw [add_assoc]
          _ ≤ (1 + (m : ℝ≥0∞) * x) + (1 + (m : ℝ≥0∞) * x) * x := by
              gcongr
              exact le_mul_of_one_le_left' le_self_add
          _ = (1 + (m : ℝ≥0∞) * x) * (1 + x) := by rw [mul_add, mul_one]
          _ ≤ (1 + x) ^ m * (1 + x) := by gcongr
    have hbern : (2 : ℝ≥0∞) ≤ (1 + x) ^ k :=
      calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
        _ ≤ 1 + (k : ℝ≥0∞) * x := by gcongr
        _ ≤ (1 + x) ^ k := hbern_all k
    have h2 : (1 - x) ^ k * 2 ≤ 1 :=
      le_trans (mul_le_mul_right hbern _) hpow
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    simpa [one_mul] using h2
  rw [pow_mul]
  exact pow_le_pow_left' hbase r

/-- `(2 : ℝ≥0∞) ^ m * (3 / 4) ^ M ≤ (81 / 128) ^ m` when `4 * m ≤ M`. -/
theorem ennreal_two_pow_mul_three_fourths_pow {m M : Nat} (h : 4 * m ≤ M) :
    (2 : ℝ≥0∞) ^ m * (3 / 4 : ℝ≥0∞) ^ M ≤ (81 / 128 : ℝ≥0∞) ^ m := by
  have h34 : (3 / 4 : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hle : (3 / 4 : ℝ≥0∞) ^ M ≤ (3 / 4 : ℝ≥0∞) ^ (4 * m) := ennreal_pow_antitone h34 h
  calc (2 : ℝ≥0∞) ^ m * (3 / 4 : ℝ≥0∞) ^ M
      ≤ (2 : ℝ≥0∞) ^ m * (3 / 4 : ℝ≥0∞) ^ (4 * m) := by gcongr
    _ = (2 * (3 / 4 : ℝ≥0∞) ^ 4) ^ m := by rw [pow_mul, mul_pow]
    _ = (81 / 128 : ℝ≥0∞) ^ m := by rw [ennreal_two_mul_three_fourths_pow4]

/-! ## Section 2: Heavy-Cell Counter & Exponential Moment Bound over `replicate` -/

def countIn {Z C : Type} (U : C → Prop) [DecidablePred U] (f : Z → C) (l : List Z) : Nat :=
  (l.filter (fun z => decide (U (f z)))).length

theorem countIn_nil {Z C : Type} (U : C → Prop) [DecidablePred U] (f : Z → C) :
    countIn U f [] = 0 := rfl

theorem countIn_cons {Z C : Type} (U : C → Prop) [DecidablePred U] (f : Z → C)
    (z : Z) (l : List Z) :
    countIn U f (z :: l) = (if U (f z) then 1 else 0) + countIn U f l := by
  unfold countIn
  by_cases h : U (f z)
  · simp [h, Nat.add_comm]
  · simp [h]

/-- Exact `ℝ≥0∞` moment generating bound: if `1/2 ≤ Pr[U (f z)]`, then
`∫⁻ l, (1/2)^(countIn U f l) ∂𝒟[drawZ.replicate M] ≤ (3/4)^M`. -/
theorem lintegral_half_pow_countIn_le {Z C : Type}
    [MeasurableSpace (List Z)] [DiscreteMeasurableSpace (List Z)]
    (drawZ : ProbComp Z) (f : Z → C) (U : C → Prop) [DecidablePred U]
    (hU : (1 / 2 : ℝ≥0∞) ≤ Pr{let z ← drawZ}[U (f z)]) (M : Nat) :
    ∫⁻ l, (1 / 2 : ℝ≥0∞) ^ countIn U f l ∂𝒟[drawZ.replicate M] ≤ (3 / 4 : ℝ≥0∞) ^ M := by
  let _ : MeasurableSpace Z := ⊤
  induction M with
  | zero =>
    simp [OracleComp.replicate, evalDist_pure, countIn_nil]
  | succ m ih =>
    rw [OracleComp.evalDist_replicate_succ drawZ m (fun _ => Measurable.of_discrete)]
    rw [Measure.lintegral_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    have hstep : ∀ z : Z,
        ∫⁻ l, (1 / 2 : ℝ≥0∞) ^ countIn U f l ∂((𝒟[drawZ.replicate m]).map (List.cons z)) ≤
          ((if U (f z) then (1 / 2 : ℝ≥0∞) else 1)) * (3 / 4 : ℝ≥0∞) ^ m := by
      intro z
      rw [MeasureTheory.lintegral_map Measurable.of_discrete Measurable.of_discrete]
      have hcongr : ∀ l : List Z,
          (1 / 2 : ℝ≥0∞) ^ countIn U f (z :: l) =
            (if U (f z) then (1 / 2 : ℝ≥0∞) else 1) * (1 / 2 : ℝ≥0∞) ^ countIn U f l := by
        intro l
        rw [countIn_cons]
        split_ifs <;> simp [pow_add]
      simp_rw [hcongr]
      rw [lintegral_const_mul _ Measurable.of_discrete]
      gcongr
    calc ∫⁻ z, (∫⁻ l, (1 / 2 : ℝ≥0∞) ^ countIn U f l ∂((𝒟[drawZ.replicate m]).map (List.cons z))) ∂𝒟[drawZ]
        ≤ ∫⁻ z, (if U (f z) then (1 / 2 : ℝ≥0∞) else 1) * (3 / 4 : ℝ≥0∞) ^ m ∂𝒟[drawZ] :=
          lintegral_mono hstep
      _ = (∫⁻ z, (if U (f z) then (1 / 2 : ℝ≥0∞) else 1) ∂𝒟[drawZ]) * (3 / 4 : ℝ≥0∞) ^ m :=
          lintegral_mul_const _ Measurable.of_discrete
      _ ≤ (3 / 4 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) ^ m := by
          gcongr
          have hsplit : (fun z => if U (f z) then (1 / 2 : ℝ≥0∞) else 1) =
              fun z => (1 / 2 : ℝ≥0∞) + ({z | ¬ U (f z)} : Set Z).indicator (fun _ => (1 / 2 : ℝ≥0∞)) z := by
            funext z
            by_cases hz : U (f z)
            · simp [hz]
            · simp only [hz, ↓reduceIte, Set.mem_ofPred_eq, not_false_eq_true, Set.indicator_of_mem]
              exact ennreal_half_add_half.symm
          rw [hsplit, lintegral_add_left measurable_const, lintegral_const,
            OracleComp.evalDist_apply_univ_eq_one, mul_one,
            lintegral_indicator_const MeasurableSet.of_discrete]
          have hcomp : 𝒟[drawZ] {z | ¬ U (f z)} ≤ (1 / 2 : ℝ≥0∞) := by
            rw [← prEvent_eq_evalDist_of_discrete, OracleComp.prEvent_not_eq_one_sub]
            exact tsub_le_iff_left.mpr (by
              calc (1 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) := ennreal_half_add_half.symm
                _ ≤ Pr{let z ← drawZ}[U (f z)] + (1 / 2 : ℝ≥0∞) := by rw [add_comm]; gcongr)
          calc (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * 𝒟[drawZ] {z | ¬ U (f z)}
              ≤ (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) := by gcongr
            _ = (3 / 4 : ℝ≥0∞) := ennreal_half_add_quarter
      _ = (3 / 4 : ℝ≥0∞) ^ (m + 1) := by rw [pow_succ']

/-- Markov tail bound: `Pr[countIn U f tbl ≤ m] ≤ (81 / 128)^m` whenever `4 * m ≤ M`. -/
theorem prEvent_countIn_le_le {Z C : Type}
    (drawZ : ProbComp Z) (f : Z → C) (U : C → Prop) [DecidablePred U]
    (hU : (1 / 2 : ℝ≥0∞) ≤ Pr{let z ← drawZ}[U (f z)]) {m M : Nat} (hm : 4 * m ≤ M) :
    Pr{let tbl ← drawZ.replicate M}[countIn U f tbl ≤ m] ≤ (81 / 128 : ℝ≥0∞) ^ m := by
  let _ : MeasurableSpace (List Z) := ⊤
  rw [prEvent_eq_evalDist_of_discrete]
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have hsub : {tbl : List Z | countIn U f tbl ≤ m} ⊆
      {tbl : List Z | (1 / 2 : ℝ≥0∞) ^ m ≤ (1 / 2 : ℝ≥0∞) ^ countIn U f tbl} :=
    fun _ htbl => ennreal_pow_antitone hhalf htbl
  have hmarkov : (1 / 2 : ℝ≥0∞) ^ m * 𝒟[drawZ.replicate M] {tbl : List Z | countIn U f tbl ≤ m} ≤
      (3 / 4 : ℝ≥0∞) ^ M := by
    calc (1 / 2 : ℝ≥0∞) ^ m * 𝒟[drawZ.replicate M] {tbl | countIn U f tbl ≤ m}
        ≤ (1 / 2 : ℝ≥0∞) ^ m *
            𝒟[drawZ.replicate M] {tbl | (1 / 2 : ℝ≥0∞) ^ m ≤ (1 / 2 : ℝ≥0∞) ^ countIn U f tbl} := by
          exact mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ tbl, (1 / 2 : ℝ≥0∞) ^ countIn U f tbl ∂𝒟[drawZ.replicate M] :=
          mul_meas_ge_le_lintegral Measurable.of_discrete _
      _ ≤ (3 / 4 : ℝ≥0∞) ^ M := lintegral_half_pow_countIn_le drawZ f U hU M
  have hmul2 : (2 : ℝ≥0∞) ^ m * (1 / 2 : ℝ≥0∞) ^ m = 1 := by
    rw [← mul_pow, ENNReal.mul_div_cancel (by norm_num) (by norm_num), one_pow]
  calc 𝒟[drawZ.replicate M] {tbl | countIn U f tbl ≤ m}
      = ((2 : ℝ≥0∞) ^ m * (1 / 2 : ℝ≥0∞) ^ m) * 𝒟[drawZ.replicate M] {tbl | countIn U f tbl ≤ m} := by
        rw [hmul2, one_mul]
    _ = (2 : ℝ≥0∞) ^ m * ((1 / 2 : ℝ≥0∞) ^ m * 𝒟[drawZ.replicate M] {tbl | countIn U f tbl ≤ m}) := by
        rw [mul_assoc]
    _ ≤ (2 : ℝ≥0∞) ^ m * (3 / 4 : ℝ≥0∞) ^ M := by gcongr
    _ ≤ (81 / 128 : ℝ≥0∞) ^ m := ennreal_two_pow_mul_three_fourths_pow hm

/-! ## Section 3: Heavy/Light Cell Partition & Query Miss Probability -/

/-- Exact query-miss probability over `T` independent draws. -/
theorem prEvent_replicate_forall_not_mem {Z : Type} (drawZ : ProbComp Z)
    (P : Z → Prop) (T : Nat) :
    Pr{let qs ← drawZ.replicate T}[∀ q ∈ qs, ¬ P q] =
      (1 - Pr{let q ← drawZ}[P q]) ^ T := by
  let _ : MeasurableSpace Z := ⊤
  let _ : MeasurableSpace (List Z) := ⊤
  induction T with
  | zero =>
    simp [OracleComp.replicate]
  | succ t ih =>
    rw [prEvent_eq_evalDist_of_discrete,
      OracleComp.evalDist_replicate_succ drawZ t (fun _ => Measurable.of_discrete),
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    have hinner : ∀ z : Z,
        ((𝒟[drawZ.replicate t]).map (List.cons z)) {qs | ∀ q ∈ qs, ¬ P q} =
          ({z | ¬ P z} : Set Z).indicator (fun _ => (1 - Pr{let q ← drawZ}[P q]) ^ t) z := by
      intro z
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      by_cases hz : P z
      · have hempty : List.cons z ⁻¹' {qs : List Z | ∀ q ∈ qs, ¬ P q} = ∅ := by
          ext l; simp [hz]
        simp [hempty, hz]
      · have hpre : List.cons z ⁻¹' {qs : List Z | ∀ q ∈ qs, ¬ P q} =
            {qs : List Z | ∀ q ∈ qs, ¬ P q} := by
          ext l; simp [hz]
        rw [hpre, ← prEvent_eq_evalDist_of_discrete, ih]
        simp [hz]
    simp_rw [hinner]
    rw [lintegral_indicator_const MeasurableSet.of_discrete,
      ← prEvent_eq_evalDist_of_discrete, OracleComp.prEvent_not_eq_one_sub,
      mul_comm, ← pow_succ']

/-- Heavy/light cell partition: for any distribution on a finite cell space `C` (`N = |C| > 0`),
the heavy cells `U = {c | 1 / (2*N) ≤ Pr[f z = c]}` carry total probability mass `≥ 1 / 2`. -/
theorem prEvent_heavy_ge_half {Z C : Type} [Fintype C] [DecidableEq C]
    (drawZ : ProbComp Z) (f : Z → C) (hN : 0 < Fintype.card C) :
    let U : C → Prop := fun c => (1 : ℝ≥0∞) / (2 * Fintype.card C) ≤ Pr{let z ← drawZ}[f z = c]
    (1 / 2 : ℝ≥0∞) ≤ Pr{let z ← drawZ}[U (f z)] := by
  classical
  intro U
  let _ : MeasurableSpace Z := ⊤
  let p : C → ℝ≥0∞ := fun c => Pr{let z ← drawZ}[f z = c]
  let L : Finset C := Finset.univ.filter (fun c => ¬ U c)
  have hsum_L : ∑ c ∈ L, p c ≤ (1 / 2 : ℝ≥0∞) := by
    have hterm : ∀ c ∈ L, p c ≤ (1 : ℝ≥0∞) / (2 * Fintype.card C) := fun c hc =>
      le_of_not_ge (Finset.mem_filter.mp hc).2
    calc ∑ c ∈ L, p c
        ≤ ∑ _c ∈ L, ((1 : ℝ≥0∞) / (2 * Fintype.card C)) := Finset.sum_le_sum hterm
      _ = (L.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / (2 * Fintype.card C)) := by simp
      _ ≤ (Fintype.card C : ℝ≥0∞) * ((1 : ℝ≥0∞) / (2 * Fintype.card C)) := by
          gcongr; exact_mod_cast L.card_le_univ
      _ = (1 / 2 : ℝ≥0∞) := by
          have hN0 : (Fintype.card C : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
          have hNtop : (Fintype.card C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          rw [mul_one_div, mul_comm (2 : ℝ≥0∞)]
          conv_lhs => rw [show (Fintype.card C : ℝ≥0∞) / ((Fintype.card C : ℝ≥0∞) * 2) =
            ((Fintype.card C : ℝ≥0∞) * 1) / ((Fintype.card C : ℝ≥0∞) * 2) by rw [mul_one]]
          exact ENNReal.mul_div_mul_left 1 2 hN0 hNtop
  have hL_eq : Pr{let z ← drawZ}[¬ U (f z)] = ∑ c ∈ L, p c := by
    have hdisj : Set.PairwiseDisjoint (L : Set C) (fun c => {z : Z | f z = c}) := by
      intro c1 _ c2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro z h1 h2; exact hne (h1.symm.trans h2)
    have hunion : (⋃ c ∈ L, {z : Z | f z = c}) = {z : Z | ¬ U (f z)} := by
      ext z; simp [L]
    rw [prEvent_eq_evalDist_of_discrete, ← hunion,
      measure_biUnion_finset hdisj (fun _ _ => MeasurableSet.of_discrete)]
    simp [p, prEvent_eq_evalDist_of_discrete]
  have hcomp := prEvent_add_prEvent_not_eq_prEvent_true drawZ (fun z => U (f z))
  rw [OracleComp.prEvent_true_eq_one, hL_eq] at hcomp
  have hle : (1 : ℝ≥0∞) ≤ Pr{let z ← drawZ}[U (f z)] + (1 / 2 : ℝ≥0∞) := by
    calc (1 : ℝ≥0∞) = Pr{let z ← drawZ}[U (f z)] + ∑ c ∈ L, p c := hcomp.symm
      _ ≤ Pr{let z ← drawZ}[U (f z)] + (1 / 2 : ℝ≥0∞) := by gcongr
  have h12 : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  exact ENNReal.le_of_add_le_add_right h12 (by rw [ennreal_half_add_half]; exact hle)

/-- Mass of a distinct table containing `≥ m` heavy cells is at least `m / (2 * N)`. -/
theorem prEvent_mem_table_ge {Z C : Type} [Fintype C] [DecidableEq C]
    (drawZ : ProbComp Z) (f : Z → C) (tbl : List Z)
    (U : C → Prop) [DecidablePred U]
    (hUdef : ∀ c, U c → (1 : ℝ≥0∞) / (2 * Fintype.card C) ≤ Pr{let z ← drawZ}[f z = c])
    (hnodup : (tbl.map f).Nodup) :
    (countIn U f tbl : ℝ≥0∞) * ((1 : ℝ≥0∞) / (2 * Fintype.card C)) ≤
      Pr{let q ← drawZ}[f q ∈ tbl.map f] := by
  let _ : MeasurableSpace Z := ⊤
  let S : Finset C := (tbl.map f).toFinset
  let SH : Finset C := S.filter (fun c => U c)
  have hcard : countIn U f tbl ≤ SH.card := by
    have hfilt_nodup : ((tbl.filter (fun z => decide (U (f z)))).map f).Nodup :=
      hnodup.sublist (List.Sublist.map f (List.filter_sublist))
    have hlen : countIn U f tbl = ((tbl.filter (fun z => decide (U (f z)))).map f).toFinset.card := by
      unfold countIn
      rw [List.toFinset_card_of_nodup hfilt_nodup, List.length_map]
    rw [hlen]
    apply Finset.card_le_card
    intro c hc
    rw [List.mem_toFinset, List.mem_map] at hc
    rcases hc with ⟨z, hz, rfl⟩
    rw [List.mem_filter] at hz
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hz.1),
      of_decide_eq_true hz.2⟩
  have hdisj : Set.PairwiseDisjoint (SH : Set C) (fun c => {z : Z | f z = c}) := by
    intro c1 _ c2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z h1 h2; exact hne (h1.symm.trans h2)
  have hsub : (⋃ c ∈ SH, {z : Z | f z = c}) ⊆ {z : Z | f z ∈ tbl.map f} := by
    intro z hz
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hz ⊢
    rcases hz with ⟨c, hc, hfz⟩
    rw [hfz]
    exact List.mem_toFinset.mp (Finset.mem_filter.mp hc).1
  calc (countIn U f tbl : ℝ≥0∞) * ((1 : ℝ≥0∞) / (2 * Fintype.card C))
      ≤ (SH.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / (2 * Fintype.card C)) := by
        exact mul_le_mul_left (by exact_mod_cast hcard) _
    _ = ∑ _c ∈ SH, ((1 : ℝ≥0∞) / (2 * Fintype.card C)) := by simp
    _ ≤ ∑ c ∈ SH, Pr{let z ← drawZ}[f z = c] :=
        Finset.sum_le_sum fun c hc => hUdef c (Finset.mem_filter.mp hc).2
    _ = 𝒟[drawZ] (⋃ c ∈ SH, {z : Z | f z = c}) := by
        rw [measure_biUnion_finset hdisj (fun _ _ => MeasurableSet.of_discrete)]
        simp [prEvent_eq_evalDist_of_discrete]
    _ ≤ 𝒟[drawZ] {z : Z | f z ∈ tbl.map f} := measure_mono hsub
    _ = Pr{let q ← drawZ}[f q ∈ tbl.map f] := (prEvent_eq_evalDist_of_discrete _ _).symm

/-! ## Section 4: Master Non-Uniform `M · T` Birthday Collision Theorem -/

/-- A cell collision exists either inside `tbl` or between `qs` and `tbl`. -/
def HasCellCollision {Z C : Type} (f : Z → C) (tbl qs : List Z) : Prop :=
  ¬ (tbl.map f).Nodup ∨ ∃ q ∈ qs, f q ∈ tbl.map f

/-- A non-trivial collision (`f z₁ = f z₂` with `z₁ ≠ z₂`) exists inside `tbl` or between `qs` and `tbl`. -/
def HasNonTrivialCollision {Z C : Type} (f : Z → C) (tbl qs : List Z) : Prop :=
  (∃ i j : Fin tbl.length, i ≠ j ∧ f (tbl[i]) = f (tbl[j]) ∧ tbl[i] ≠ tbl[j]) ∨
  (∃ q ∈ qs, ∃ t ∈ tbl, f q = f t ∧ q ≠ t)

/-- Any cell collision without a trivial `z`-duplicate is a non-trivial collision! -/
theorem hasNonTrivialCollision_of_cellCollision {Z C : Type} {f : Z → C} {tbl qs : List Z}
    (hcell : HasCellCollision f tbl qs)
    (hnodup : tbl.Nodup) (hdisj : ∀ q ∈ qs, q ∉ tbl) :
    HasNonTrivialCollision f tbl qs := by
  rcases hcell with hdup | ⟨q, hq, hmem⟩
  · left
    rw [List.nodup_iff_injective_get] at hdup hnodup
    have hnot : ¬ Function.Injective (tbl.map f).get := hdup
    unfold Function.Injective at hnot
    push Not at hnot
    rcases hnot with ⟨i, j, hfeq, hne⟩
    let i' : Fin tbl.length := ⟨i.val, by simpa using i.isLt⟩
    let j' : Fin tbl.length := ⟨j.val, by simpa using j.isLt⟩
    refine ⟨i', j', fun h => hne (Fin.ext (congrArg (Fin.val : Fin tbl.length → Nat) h)), ?_, ?_⟩
    · simpa [i', j'] using hfeq
    · intro hzeq
      have hij : i' = j' := hnodup hzeq
      exact hne (Fin.ext (congrArg (Fin.val : Fin tbl.length → Nat) hij))
  · right
    rcases List.mem_map.mp hmem with ⟨t, ht, hft⟩
    refine ⟨q, hq, t, ht, hft.symm, ?_⟩
    intro heq
    exact hdisj q hq (heq ▸ ht)

/-- Helper: express a 2-stage `Pr{let a ← mx; let b ← my}[P a b]` as `∫⁻ a, Pr{let b ← my}[P a b] ∂𝒟[mx]`. -/
private theorem prEvent_two_bind_eq_lintegral {α β : Type}
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (mx : ProbComp α) (my : α → ProbComp β) (P : α → β → Prop) :
    Pr{let a ← mx; let b ← my a}[P a b] =
      ∫⁻ a, Pr{let b ← my a}[P a b] ∂𝒟[mx] := by
  let _ : MeasurableSpace (α × β) := ⊤
  have heq : Pr{let a ← mx; let b ← my a}[P a b] =
      Pr{let p ← (do let a ← mx; let b ← my a; pure (a, b))}[P p.1 p.2] := by
    simp
  rw [heq, prEvent_bind_eq_lintegral_of_discrete]
  congr 1; funext a
  simp

/-- Master non-uniform cell-collision bound: for ANY distribution `drawZ` and ANY map `f : Z → C`:
`Pr[¬ HasCellCollision f tbl qs] ≤ (81 / 128)^m + (1 / 2)^r`
whenever `4 * m ≤ M`, `2 * |C| ≤ k * m`, and `k * r ≤ T`. -/
theorem prEvent_not_hasCellCollision_le {Z C : Type} [Fintype C] [DecidableEq C]
    (drawZ : ProbComp Z) (f : Z → C) (hN : 0 < Fintype.card C)
    {M T m k r : Nat} (hmM : 4 * m ≤ M)
    (hkm : 2 * Fintype.card C ≤ k * m) (hkrT : k * r ≤ T) :
    Pr{let tbl ← drawZ.replicate M; let qs ← drawZ.replicate T}[¬ HasCellCollision f tbl qs] ≤
      (81 / 128 : ℝ≥0∞) ^ m + (1 / 2 : ℝ≥0∞) ^ r := by
  classical
  let _ : MeasurableSpace (List Z) := ⊤
  let U : C → Prop := fun c => (1 : ℝ≥0∞) / (2 * Fintype.card C) ≤ Pr{let z ← drawZ}[f z = c]
  have hUhalf : (1 / 2 : ℝ≥0∞) ≤ Pr{let z ← drawZ}[U (f z)] :=
    prEvent_heavy_ge_half drawZ f hN
  rw [prEvent_two_bind_eq_lintegral]
  have hpoint : ∀ tbl : List Z,
      Pr{let qs ← drawZ.replicate T}[¬ HasCellCollision f tbl qs] ≤
        ({tbl : List Z | countIn U f tbl ≤ m} : Set (List Z)).indicator (fun _ => (1 : ℝ≥0∞)) tbl +
        (1 / 2 : ℝ≥0∞) ^ r := by
    intro tbl
    by_cases hlow : countIn U f tbl ≤ m
    · simp only [Set.mem_ofPred_eq, hlow, Set.indicator_of_mem]
      exact le_trans (prEvent_le_one _) le_self_add
    · simp only [Set.mem_ofPred_eq, hlow, not_false_eq_true, Set.indicator_of_notMem, zero_add]
      by_cases hnodup : (tbl.map f).Nodup
      · have hgt : m ≤ countIn U f tbl := by omega
        have hnotcell : (fun qs : List Z => ¬ HasCellCollision f tbl qs) =
            fun qs => ∀ q ∈ qs, ¬ (f q ∈ tbl.map f) := by
          funext qs; unfold HasCellCollision; simp [hnodup]
        rw [hnotcell, prEvent_replicate_forall_not_mem]
        have hmass : (m : ℝ≥0∞) * ((1 : ℝ≥0∞) / (2 * Fintype.card C)) ≤
            Pr{let q ← drawZ}[f q ∈ tbl.map f] :=
          le_trans (mul_le_mul_left (by exact_mod_cast hgt) _)
            (prEvent_mem_table_ge drawZ f tbl U (fun _ h => h) hnodup)
        have hkx : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) * Pr{let q ← drawZ}[f q ∈ tbl.map f] := by
          have h2Npos : (0 : ℝ≥0∞) < 2 * Fintype.card C := by
            have : 0 < 2 * Fintype.card C := by omega
            exact_mod_cast this
          have h2Ntop : (2 * Fintype.card C : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _)
          calc (1 : ℝ≥0∞)
              = (2 * Fintype.card C : ℝ≥0∞) * ((1 : ℝ≥0∞) / (2 * Fintype.card C)) := by
                rw [mul_one_div, ENNReal.div_self (ne_of_gt h2Npos) h2Ntop]
            _ ≤ ((k * m : Nat) : ℝ≥0∞) * ((1 : ℝ≥0∞) / (2 * Fintype.card C)) := by
                gcongr; exact_mod_cast hkm
            _ = (k : ℝ≥0∞) * ((m : ℝ≥0∞) * ((1 : ℝ≥0∞) / (2 * Fintype.card C))) := by
                rw [Nat.cast_mul, mul_assoc]
            _ ≤ (k : ℝ≥0∞) * Pr{let q ← drawZ}[f q ∈ tbl.map f] := by gcongr
        have h1sub : (1 - Pr{let q ← drawZ}[f q ∈ tbl.map f]) ≤ 1 := tsub_le_self
        calc (1 - Pr{let q ← drawZ}[f q ∈ tbl.map f]) ^ T
            ≤ (1 - Pr{let q ← drawZ}[f q ∈ tbl.map f]) ^ (k * r) :=
              ennreal_pow_antitone h1sub hkrT
          _ ≤ (1 / 2 : ℝ≥0∞) ^ r :=
              ennreal_one_sub_pow_le_half_pow (prEvent_le_one _) hkx
      · have hzero : Pr{let qs ← drawZ.replicate T}[¬ HasCellCollision f tbl qs] = 0 := by
          apply prEvent_eq_zero_of_forall_mem_support
          intro qs _ hnc; exact hnc (Or.inl hnodup)
        rw [hzero]; exact zero_le
  calc ∫⁻ tbl, Pr{let qs ← drawZ.replicate T}[¬ HasCellCollision f tbl qs] ∂𝒟[drawZ.replicate M]
      ≤ ∫⁻ tbl, (({tbl | countIn U f tbl ≤ m} : Set (List Z)).indicator (fun _ => (1 : ℝ≥0∞)) tbl +
          (1 / 2 : ℝ≥0∞) ^ r) ∂𝒟[drawZ.replicate M] := lintegral_mono hpoint
    _ = 𝒟[drawZ.replicate M] {tbl | countIn U f tbl ≤ m} + (1 / 2 : ℝ≥0∞) ^ r := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_indicator_const MeasurableSet.of_discrete, one_mul,
          lintegral_const, OracleComp.evalDist_apply_univ_eq_one, mul_one]
    _ = Pr{let tbl ← drawZ.replicate M}[countIn U f tbl ≤ m] + (1 / 2 : ℝ≥0∞) ^ r := by
        rw [prEvent_eq_evalDist_of_discrete]
    _ ≤ (81 / 128 : ℝ≥0∞) ^ m + (1 / 2 : ℝ≥0∞) ^ r :=
        add_le_add_left (prEvent_countIn_le_le drawZ f U hUhalf hmM) _

/-! ## Section 5: Trivial-Collision Union Bound & Complete Non-Trivial Collision Theorem -/

private theorem prEvent_mem_list_le {Z : Type} (drawZ : ProbComp Z) {Q : ℝ≥0∞}
    (hunif : ∀ z0 : Z, Pr{let z ← drawZ}[z = z0] ≤ 1 / Q) (l : List Z) :
    Pr{let z ← drawZ}[z ∈ l] ≤ (l.length : ℝ≥0∞) * (1 / Q) := by
  let _ : MeasurableSpace Z := ⊤
  induction l with
  | nil =>
    rw [show Pr{let z ← drawZ}[z ∈ ([] : List Z)] = 0 from
      prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ h => List.not_mem_nil h)]
    simp
  | cons a t ih =>
    have hsub : {z : Z | z ∈ a :: t} ⊆ {z | z = a} ∪ {z | z ∈ t} := by
      intro z hz; simpa using hz
    rw [prEvent_eq_evalDist_of_discrete]
    calc 𝒟[drawZ] {z | z ∈ a :: t}
        ≤ 𝒟[drawZ] ({z | z = a} ∪ {z | z ∈ t}) := measure_mono hsub
      _ ≤ 𝒟[drawZ] {z | z = a} + 𝒟[drawZ] {z | z ∈ t} := measure_union_le _ _
      _ = Pr{let z ← drawZ}[z = a] + Pr{let z ← drawZ}[z ∈ t] := by
          simp [prEvent_eq_evalDist_of_discrete]
      _ ≤ (1 / Q) + (t.length : ℝ≥0∞) * (1 / Q) := add_le_add (hunif a) ih
      _ = ((a :: t).length : ℝ≥0∞) * (1 / Q) := by
          simp [Nat.cast_succ, add_mul, add_comm]

private theorem replicate_support_length {Z : Type} (drawZ : ProbComp Z) (n : Nat) :
    ∀ l ∈ support (drawZ.replicate n), l.length = n := by
  induction n with
  | zero => intro l hl; simp [OracleComp.replicate] at hl; simp [hl]
  | succ s ihs =>
    intro l hl
    rw [OracleComp.replicate_succ_bind] at hl
    rcases (MonadAttach.mem_support_bind).mp hl with ⟨z, _, hl'⟩
    rcases (MonadAttach.mem_support_bind).mp hl' with ⟨rest, hrest, hl''⟩
    simp only [support_pure, Set.mem_singleton_iff] at hl''
    subst hl''
    simp [ihs rest hrest]

/-- Probability that `M` iid draws from a `≤ 1/Q`-bounded source contain a duplicate is `≤ M * M / Q`. -/
theorem prEvent_not_nodup_replicate_le {Z : Type} (drawZ : ProbComp Z) {Q : ℝ≥0∞}
    (hunif : ∀ z0 : Z, Pr{let z ← drawZ}[z = z0] ≤ 1 / Q) (M : Nat) :
    Pr{let l ← drawZ.replicate M}[¬ l.Nodup] ≤ (M * M : ℝ≥0∞) / Q := by
  let _ : MeasurableSpace Z := ⊤
  let _ : MeasurableSpace (List Z) := ⊤
  have hbound : ∀ n : Nat,
      Pr{let l ← drawZ.replicate n}[¬ l.Nodup] ≤ (n * n : ℝ≥0∞) * (1 / Q) := by
    intro n
    induction n with
    | zero => simp [OracleComp.replicate]
    | succ t ih =>
      rw [prEvent_eq_evalDist_of_discrete,
        OracleComp.evalDist_replicate_succ drawZ t (fun _ => Measurable.of_discrete),
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
      have hstep : ∀ z : Z,
          ((𝒟[drawZ.replicate t]).map (List.cons z)) {l | ¬ l.Nodup} ≤
            𝒟[drawZ.replicate t] {l | z ∈ l} + 𝒟[drawZ.replicate t] {l | ¬ l.Nodup} := by
        intro z
        rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        have hsub : List.cons z ⁻¹' {l : List Z | ¬ l.Nodup} ⊆
            {l | z ∈ l} ∪ {l | ¬ l.Nodup} := by
          intro l hl; simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.nodup_cons, not_and] at hl
          by_cases hzl : z ∈ l
          · exact Or.inl hzl
          · exact Or.inr (hl hzl)
        exact le_trans (measure_mono hsub) (measure_union_le _ _)
      -- Use `prEvent_bind_bind_swap` directly — zero product-measure boilerplate!
      have hcross : ∫⁻ z, 𝒟[drawZ.replicate t] {l | z ∈ l} ∂𝒟[drawZ] ≤ (t : ℝ≥0∞) * (1 / Q) := by
        have h1 : ∫⁻ z, 𝒟[drawZ.replicate t] {l | z ∈ l} ∂𝒟[drawZ] =
            Pr{let z ← drawZ; let l ← drawZ.replicate t}[z ∈ l] := by
          rw [prEvent_two_bind_eq_lintegral]
          simp [prEvent_eq_evalDist_of_discrete]
        rw [h1]
        have hswap : Pr{let z ← drawZ; let l ← drawZ.replicate t}[z ∈ l] =
            Pr{let l ← drawZ.replicate t; let z ← drawZ}[z ∈ l] := by
          simpa only [map_eq_bind_pure_comp, Function.comp_def] using OracleComp.prEvent_bind_bind_swap drawZ (drawZ.replicate t) (fun z l => pure (z ∈ l))
        rw [hswap, prEvent_two_bind_eq_lintegral]
        have hae : ∀ᵐ l ∂𝒟[drawZ.replicate t], Pr{let z ← drawZ}[z ∈ l] ≤ (t : ℝ≥0∞) * (1 / Q) := by
          refine (OracleComp.ae_evalDist_of_forall_mem_support _ (replicate_support_length drawZ t)).mono ?_
          intro l hl; rw [← hl]; exact prEvent_mem_list_le drawZ hunif l
        calc ∫⁻ l, Pr{let z ← drawZ}[z ∈ l] ∂𝒟[drawZ.replicate t]
            ≤ ∫⁻ _l, ((t : ℝ≥0∞) * (1 / Q)) ∂𝒟[drawZ.replicate t] := lintegral_mono_ae hae
          _ = (t : ℝ≥0∞) * (1 / Q) := by
              rw [lintegral_const, OracleComp.evalDist_apply_univ_eq_one, mul_one]
      calc ∫⁻ z, ((𝒟[drawZ.replicate t]).map (List.cons z)) {l | ¬ l.Nodup} ∂𝒟[drawZ]
          ≤ ∫⁻ z, (𝒟[drawZ.replicate t] {l | z ∈ l} + 𝒟[drawZ.replicate t] {l | ¬ l.Nodup}) ∂𝒟[drawZ] :=
            lintegral_mono hstep
        _ = (∫⁻ z, 𝒟[drawZ.replicate t] {l | z ∈ l} ∂𝒟[drawZ]) +
              𝒟[drawZ.replicate t] {l | ¬ l.Nodup} := by
            rw [lintegral_add_right _ measurable_const, lintegral_const,
              OracleComp.evalDist_apply_univ_eq_one, mul_one]
        _ ≤ (t : ℝ≥0∞) * (1 / Q) + (t * t : ℝ≥0∞) * (1 / Q) := by
            rw [← prEvent_eq_evalDist_of_discrete]
            exact add_le_add hcross ih
        _ ≤ ((t + 1 : Nat) * (t + 1 : Nat) : ℝ≥0∞) * (1 / Q) := by
            rw [← add_mul]
            refine mul_le_mul_left ?_ _
            have hnat : t + t * t ≤ (t + 1) * (t + 1) := by nlinarith
            exact_mod_cast hnat
  calc Pr{let l ← drawZ.replicate M}[¬ l.Nodup]
      ≤ (M * M : ℝ≥0∞) * (1 / Q) := hbound M
    _ = (M * M : ℝ≥0∞) / Q := by rw [mul_one_div]

/-- Probability that any of `T` iid queries hits an exact `z`-value in a table of `M` draws is `≤ M * T / Q`. -/
theorem prEvent_exists_mem_table_le {Z : Type} (drawZ : ProbComp Z) {Q : ℝ≥0∞}
    (hunif : ∀ z0 : Z, Pr{let z ← drawZ}[z = z0] ≤ 1 / Q) (M T : Nat) :
    Pr{let tbl ← drawZ.replicate M; let qs ← drawZ.replicate T}[∃ q ∈ qs, q ∈ tbl] ≤
      (M * T : ℝ≥0∞) / Q := by
  let _ : MeasurableSpace Z := ⊤
  let _ : MeasurableSpace (List Z) := ⊤
  have hqs : ∀ (tbl : List Z),
      Pr{let qs ← drawZ.replicate T}[∃ q ∈ qs, q ∈ tbl] ≤
        (T : ℝ≥0∞) * ((tbl.length : ℝ≥0∞) * (1 / Q)) := by
    intro tbl
    induction T with
    | zero => simp [OracleComp.replicate]
    | succ t ih =>
      rw [prEvent_eq_evalDist_of_discrete,
        OracleComp.evalDist_replicate_succ drawZ t (fun _ => Measurable.of_discrete),
        Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
      have hstep : ∀ z : Z,
          ((𝒟[drawZ.replicate t]).map (List.cons z)) {qs | ∃ q ∈ qs, q ∈ tbl} ≤
            ({z : Z | z ∈ tbl} : Set Z).indicator 1 z +
            Pr{let qs ← drawZ.replicate t}[∃ q ∈ qs, q ∈ tbl] := by
        intro z
        rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        by_cases hzt : z ∈ tbl
        · simp only [Set.mem_ofPred_eq, hzt, Set.indicator_of_mem, Pi.one_apply]
          exact le_trans (le_trans (measure_mono (Set.subset_univ _))
            (by rw [OracleComp.evalDist_apply_univ_eq_one])) le_self_add
        · have hpre : List.cons z ⁻¹' {qs : List Z | ∃ q ∈ qs, q ∈ tbl} =
              {qs : List Z | ∃ q ∈ qs, q ∈ tbl} := by
            ext qs; simp [hzt]
          rw [hpre, ← prEvent_eq_evalDist_of_discrete]
          simp [hzt]
      calc ∫⁻ z, ((𝒟[drawZ.replicate t]).map (List.cons z)) {qs | ∃ q ∈ qs, q ∈ tbl} ∂𝒟[drawZ]
          ≤ ∫⁻ z, (({z | z ∈ tbl} : Set Z).indicator 1 z +
              Pr{let qs ← drawZ.replicate t}[∃ q ∈ qs, q ∈ tbl]) ∂𝒟[drawZ] := lintegral_mono hstep
        _ = Pr{let z ← drawZ}[z ∈ tbl] + Pr{let qs ← drawZ.replicate t}[∃ q ∈ qs, q ∈ tbl] := by
            rw [lintegral_add_right _ measurable_const, lintegral_indicator_one MeasurableSet.of_discrete,
              ← prEvent_eq_evalDist_of_discrete, lintegral_const,
              OracleComp.evalDist_apply_univ_eq_one, mul_one]
        _ ≤ (tbl.length : ℝ≥0∞) * (1 / Q) + (t : ℝ≥0∞) * ((tbl.length : ℝ≥0∞) * (1 / Q)) :=
            add_le_add (prEvent_mem_list_le drawZ hunif tbl) ih
        _ = ((t + 1 : Nat) : ℝ≥0∞) * ((tbl.length : ℝ≥0∞) * (1 / Q)) := by
            rw [Nat.cast_succ, add_mul, one_mul, add_comm]
  rw [prEvent_two_bind_eq_lintegral]
  have hae : ∀ᵐ tbl ∂𝒟[drawZ.replicate M],
      Pr{let qs ← drawZ.replicate T}[∃ q ∈ qs, q ∈ tbl] ≤ (M * T : ℝ≥0∞) / Q := by
    refine (OracleComp.ae_evalDist_of_forall_mem_support _ (replicate_support_length drawZ M)).mono ?_
    intro tbl hlen
    calc Pr{let qs ← drawZ.replicate T}[∃ q ∈ qs, q ∈ tbl]
        ≤ (T : ℝ≥0∞) * ((tbl.length : ℝ≥0∞) * (1 / Q)) := hqs tbl
      _ = (M * T : ℝ≥0∞) / Q := by
          rw [hlen, mul_one_div, ← mul_div_assoc, mul_comm (T : ℝ≥0∞)]
  calc ∫⁻ tbl, Pr{let qs ← drawZ.replicate T}[∃ q ∈ qs, q ∈ tbl] ∂𝒟[drawZ.replicate M]
      ≤ ∫⁻ _tbl, ((M * T : ℝ≥0∞) / Q) ∂𝒟[drawZ.replicate M] := lintegral_mono_ae hae
    _ = (M * T : ℝ≥0∞) / Q := by
        rw [lintegral_const, OracleComp.evalDist_apply_univ_eq_one, mul_one]

/-- **MASTER WAVE-4 BIRTHDAY THEOREM**:
For ANY finite cell space `C` (`N = |C| > 0`), ANY function `f : Z → C`, and ANY source `drawZ`
with single-point mass `≤ 1 / Q`:
  `Pr[¬ HasNonTrivialCollision f tbl qs] ≤ (81/128)^m + (1/2)^r + (M*M)/Q + (M*T)/Q`
whenever `4 * m ≤ M`, `2 * |C| ≤ k * m`, and `k * r ≤ T`. -/
theorem prEvent_not_hasNonTrivialCollision_le {Z C : Type} [Fintype C] [DecidableEq C]
    (drawZ : ProbComp Z) (f : Z → C) (hN : 0 < Fintype.card C) {Q : ℝ≥0∞}
    (hunif : ∀ z0 : Z, Pr{let z ← drawZ}[z = z0] ≤ 1 / Q)
    {M T m k r : Nat} (hmM : 4 * m ≤ M)
    (hkm : 2 * Fintype.card C ≤ k * m) (hkrT : k * r ≤ T) :
    Pr{let tbl ← drawZ.replicate M; let qs ← drawZ.replicate T}[¬ HasNonTrivialCollision f tbl qs] ≤
      (81 / 128 : ℝ≥0∞) ^ m + (1 / 2 : ℝ≥0∞) ^ r + (M * M : ℝ≥0∞) / Q + (M * T : ℝ≥0∞) / Q := by
  let prog : ProbComp (List Z × List Z) := do
    let tbl ← drawZ.replicate M
    let qs ← drawZ.replicate T
    return (tbl, qs)
  let _ : MeasurableSpace (List Z × List Z) := ⊤
  have hsub : {p : List Z × List Z | ¬ HasNonTrivialCollision f p.1 p.2} ⊆
      {p | ¬ HasCellCollision f p.1 p.2} ∪ {p | ¬ p.1.Nodup} ∪ {p | ∃ q ∈ p.2, q ∈ p.1} := by
    intro ⟨tbl, qs⟩ hnt
    by_cases hcell : HasCellCollision f tbl qs
    · by_cases hnd : tbl.Nodup
      · by_cases hhit : ∃ q ∈ qs, q ∈ tbl
        · exact Or.inr hhit
        · exfalso
          exact hnt (hasNonTrivialCollision_of_cellCollision hcell hnd (by push Not at hhit; exact hhit))
      · exact Or.inl (Or.inr hnd)
    · exact Or.inl (Or.inl hcell)
  have hmeas : Pr{let p ← prog}[¬ HasNonTrivialCollision f p.1 p.2] ≤
      Pr{let p ← prog}[¬ HasCellCollision f p.1 p.2] +
      Pr{let p ← prog}[¬ p.1.Nodup] +
      Pr{let p ← prog}[∃ q ∈ p.2, q ∈ p.1] := by
    simp only [prEvent_eq_evalDist_of_discrete]
    calc 𝒟[prog] {p | ¬ HasNonTrivialCollision f p.1 p.2}
        ≤ 𝒟[prog] ({p | ¬ HasCellCollision f p.1 p.2} ∪ {p | ¬ p.1.Nodup} ∪ {p | ∃ q ∈ p.2, q ∈ p.1}) :=
          measure_mono hsub
      _ ≤ 𝒟[prog] ({p | ¬ HasCellCollision f p.1 p.2} ∪ {p | ¬ p.1.Nodup}) +
            𝒟[prog] {p | ∃ q ∈ p.2, q ∈ p.1} := measure_union_le _ _
      _ ≤ 𝒟[prog] {p | ¬ HasCellCollision f p.1 p.2} + 𝒟[prog] {p | ¬ p.1.Nodup} +
            𝒟[prog] {p | ∃ q ∈ p.2, q ∈ p.1} :=
          add_le_add_left (measure_union_le _ _) _
  have h1 : Pr{let p ← prog}[¬ HasCellCollision f p.1 p.2] =
      Pr{let tbl ← drawZ.replicate M; let qs ← drawZ.replicate T}[¬ HasCellCollision f tbl qs] := by
    simp [prog]
  have h2 : Pr{let p ← prog}[¬ p.1.Nodup] = Pr{let tbl ← drawZ.replicate M}[¬ tbl.Nodup] := by
    let _ : MeasurableSpace (List Z) := ⊤
    have hstep : Pr{let p ← prog}[¬ p.1.Nodup] =
        Pr{let tbl ← drawZ.replicate M; let _qs ← drawZ.replicate T}[¬ tbl.Nodup] := by
      simp [prog]
    rw [hstep, prEvent_two_bind_eq_lintegral]
    have hconst : ∀ tbl : List Z,
        Pr{let _qs ← drawZ.replicate T}[¬ tbl.Nodup] =
          ({t : List Z | ¬ t.Nodup} : Set (List Z)).indicator 1 tbl := by
      intro tbl
      by_cases h : ¬ tbl.Nodup
      · simp [h, OracleComp.prEvent_true_eq_one]
      · simp only [Set.mem_ofPred_eq, h, not_false_eq_true, Set.indicator_of_notMem]
        exact prEvent_eq_zero_of_forall_mem_support _ _ (fun _ _ hn => hn)
    simp_rw [hconst]
    rw [lintegral_indicator_one MeasurableSet.of_discrete, ← prEvent_eq_evalDist_of_discrete]
  have h3 : Pr{let p ← prog}[∃ q ∈ p.2, q ∈ p.1] =
      Pr{let tbl ← drawZ.replicate M; let qs ← drawZ.replicate T}[∃ q ∈ qs, q ∈ tbl] := by
    simp [prog]
  have h0 : Pr{let tbl ← drawZ.replicate M; let qs ← drawZ.replicate T}[¬ HasNonTrivialCollision f tbl qs] =
      Pr{let p ← prog}[¬ HasNonTrivialCollision f p.1 p.2] := by
    simp [prog]
  rw [h0]
  calc Pr{let p ← prog}[¬ HasNonTrivialCollision f p.1 p.2]
      ≤ Pr{let tbl ← drawZ.replicate M; let qs ← drawZ.replicate T}[¬ HasCellCollision f tbl qs] +
        Pr{let tbl ← drawZ.replicate M}[¬ tbl.Nodup] +
        Pr{let tbl ← drawZ.replicate M; let qs ← drawZ.replicate T}[∃ q ∈ qs, q ∈ tbl] := by
          rw [← h1, ← h2, ← h3]; exact hmeas
    _ ≤ ((81 / 128 : ℝ≥0∞) ^ m + (1 / 2 : ℝ≥0∞) ^ r) +
        (M * M : ℝ≥0∞) / Q + (M * T : ℝ≥0∞) / Q :=
        add_le_add (add_le_add
          (prEvent_not_hasCellCollision_le drawZ f hN hmM hkm hkrT)
          (prEvent_not_nodup_replicate_le drawZ hunif M))
          (prEvent_exists_mem_table_le drawZ hunif M T)
    _ = (81 / 128 : ℝ≥0∞) ^ m + (1 / 2 : ℝ≥0∞) ^ r + (M * M : ℝ≥0∞) / Q + (M * T : ℝ≥0∞) / Q := by
        ac_rfl

/-! ## Section 6: Universal Deterministic-Prefix Bridge into `executeRandomized` -/

/-- If a deterministic prefix of `steps₁` steps executes cleanly without halting or requesting
randomness (`exit = .unfinished`) to state `s₁` with cycle cost `c`, then `executeRandomized`
from `s₀` for `steps₁ + steps₂` steps equals charging `c` onto `executeRandomized` from `s₁`. -/
theorem executeRandomized_of_det_prefix (image : Riscv.Image)
    (steps₁ steps₂ : Nat) (s₀ s₁ : Riscv.State) (c : Nat)
    (regions : Option Riscv.MemoryRegions)
    (hdet : Riscv.execute image steps₁ s₀ regions = { exit := .unfinished, state := s₁, cycles := c }) :
    Riscv.executeRandomized image (steps₁ + steps₂) s₀ regions =
      (fun r => r.charge c) <$> Riscv.executeRandomized image steps₂ s₁ regions := by
  induction steps₁ generalizing s₀ c with
  | zero =>
    simp only [Riscv.execute, Nat.zero_add] at hdet ⊢
    cases hdet
    simp [Riscv.Execution.charge]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [Riscv.execute, Riscv.executeRandomized] at hdet ⊢
    split at hdet
    · simp only [Riscv.fetchFault] at hdet
      split at hdet <;> simp at hdet
    · simp only [Riscv.haltResult] at hdet
      split at hdet <;> simp at hdet
    · rename_i instr hne_ecall
      split at hdet
      · split at hdet
        · simp at hdet
        · rename_i next hord
          cases hrec : Riscv.execute image k next regions with
          | mk ex st cyc =>
            rw [hrec] at hdet
            simp only [Riscv.Execution.charge, Riscv.Execution.mk.injEq] at hdet
            rcases hdet with ⟨rfl, rfl, rfl⟩
            have hih := ih next cyc hrec
            rw [hih, Functor.map_map]
            congr 1; funext r
            simp [Riscv.Execution.charge]; omega
      · simp at hdet

end HermiteSVP.W4.BirthdayVCVio

#print axioms HermiteSVP.W4.BirthdayVCVio.prEvent_not_hasNonTrivialCollision_le
#print axioms HermiteSVP.W4.BirthdayVCVio.executeRandomized_of_det_prefix
