import Submission.Klein.KleinSpec
import Submission.Math.Klein1D
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Adapted Weighted-Tick Stochastic Domination Framework & `Klein1D` Dominator (`Klein1DTickDom`)

Provides the clean measure-theoretic foundation for the global `B6` Chebyshev tick cap:
1. **Algebraic `DiscDist` Closure:** `conv_comm`, `conv_assoc`, `conv_dirac_zero_left`,
   `conv_iidSum`, `conv_mono_stochDom`, `stochDom_iidSum_mono`, `tail_compoundDist_eq`.
2. **Dynamic-Credit `lintegral` Domination (`PaddedTickDom`):**
   - `paddedTickDom_pure`, `paddedTickDom_mono`, `paddedTickDom_bind` (12-line exact bind rule
     handling arbitrary history-dependent 1-slot potential credit `rem : α → Nat`!),
   - `paddedTickDom_bind_const`, `paddedTickDom_map`, `paddedTickDom_add_const`,
   - `prEvent_ticks_gt_of_paddedTickDom` (direct `Pr{...}[B < q - r.2] ≤ (iidSum N ν).tail B`).
3. **Exact Conditional-Attempt `Klein1D` Dominator (`klein1DCondDomDist`):**
   - Decouples accepting and rejecting outer attempts cleanly:
     `klein1DCondDomDist = conv klein1DAccDomDist (compoundDist (geom0Dist (3929/10000)) klein1DRejDomDist)`,
   - Certifies `HasFiniteSecondMoment`, `expect ≤ 30`, `variance ≤ 550`,
   - Proves the exact renewal identity
     `tail B = (3929/10000) * acc.tail B + (1 - 3929/10000) * (conv rej dom).tail B`
     and `StochDom klein1DAccDomDist (conv klein1DRejDomDist klein1DCondDomDist)`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators ENNReal
open MeasureTheory OracleComp SampleableType
open Submission.Math.ChebyshevCap Submission.Math.Klein1D

-- =====================================================================
-- Section 1: Pure `DiscDist` Convolution & Compound-Tail Algebra
-- =====================================================================

theorem discDist_ext {p q : DiscDist} (h : ∀ n, p.pmf n = q.pmf n) : p = q := by
  cases p; cases q; congr 1; funext n; exact h n

theorem discDist_tail_eq_of_pmf {p q : DiscDist} (h : ∀ n, p.pmf n = q.pmf n) (t : ℕ) :
    p.tail t = q.tail t := by
  rw [discDist_ext h]

theorem discDist_conv_comm (p q : DiscDist) : DiscDist.conv p q = DiscDist.conv q p := by
  apply discDist_ext; intro k
  change (∑ i ∈ Finset.range (k + 1), p.pmf i * q.pmf (k - i)) =
    ∑ i ∈ Finset.range (k + 1), q.pmf i * p.pmf (k - i)
  rw [← Finset.sum_range_reflect (fun i => q.pmf i * p.pmf (k - i)) (k + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : k + 1 - 1 - i = k - i := by omega
  have h2 : k - (k - i) = i := by omega
  rw [h1, h2, mul_comm]

theorem discDist_conv_dirac_zero_left (p : DiscDist) :
    DiscDist.conv (DiscDist.dirac 0) p = p := by
  apply discDist_ext; intro k
  change (∑ i ∈ Finset.range (k + 1), (if i = 0 then (1 : ℝ) else 0) * p.pmf (k - i)) = p.pmf k
  rw [Finset.sum_eq_single 0]
  · simp only [↓reduceIte, one_mul, Nat.sub_zero]
  · intro i _ hi0; simp only [hi0, ↓reduceIte, zero_mul]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0

theorem discDist_conv_dirac_zero_right (p : DiscDist) :
    DiscDist.conv p (DiscDist.dirac 0) = p := by
  rw [discDist_conv_comm, discDist_conv_dirac_zero_left]

theorem discDist_conv_assoc (p q r : DiscDist) :
    DiscDist.conv (DiscDist.conv p q) r = DiscDist.conv p (DiscDist.conv q r) := by
  apply discDist_ext; intro k
  change (∑ m ∈ Finset.range (k + 1),
      (∑ i ∈ Finset.range (m + 1), p.pmf i * q.pmf (m - i)) * r.pmf (k - m)) =
    ∑ i ∈ Finset.range (k + 1),
      p.pmf i * ∑ j ∈ Finset.range (k - i + 1), q.pmf j * r.pmf (k - i - j)
  have hL : (∑ m ∈ Finset.range (k + 1),
      (∑ i ∈ Finset.range (m + 1), p.pmf i * q.pmf (m - i)) * r.pmf (k - m)) =
      ∑ m ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
        if i ≤ m then p.pmf i * q.pmf (m - i) * r.pmf (k - m) else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun i _ => rfl
    ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.mul_sum]
  have hfilt : (∑ m ∈ Finset.range (k + 1),
      if i ≤ m then p.pmf i * q.pmf (m - i) * r.pmf (k - m) else 0) =
      ∑ m ∈ (Finset.range (k + 1)).filter (fun m => i ≤ m),
        p.pmf i * q.pmf (m - i) * r.pmf (k - m) := (Finset.sum_filter _ _).symm
  rw [hfilt]
  refine Finset.sum_bij (fun m _ => m - i) ?_ ?_ ?_ ?_
  · intro m hm
    have ⟨h1, h2⟩ := Finset.mem_filter.mp hm
    have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
    exact Finset.mem_range.mpr (by omega)
  · intro m1 hm1 m2 hm2 hEq
    have h1 := (Finset.mem_filter.mp hm1).2
    have h2 := (Finset.mem_filter.mp hm2).2
    omega
  · intro j hj
    have hjle : j ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine ⟨i + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro m hm
    have h2 := (Finset.mem_filter.mp hm).2
    rw [show k - i - (m - i) = k - m by omega, mul_assoc]

theorem discDist_conv_iidSum (N1 N2 : ℕ) (ν : DiscDist) :
    DiscDist.conv (DiscDist.iidSum N1 ν) (DiscDist.iidSum N2 ν) = DiscDist.iidSum (N1 + N2) ν := by
  induction N1 with
  | zero =>
    rw [Nat.zero_add]; exact discDist_conv_dirac_zero_left _
  | succ n ih =>
    rw [Nat.succ_add]; change DiscDist.conv (DiscDist.conv ν (DiscDist.iidSum n ν)) (DiscDist.iidSum N2 ν) =
      DiscDist.conv ν (DiscDist.iidSum (n + N2) ν)
    rw [discDist_conv_assoc, ih]

theorem discDist_conv_mono_stochDom {p1 p2 q1 q2 : DiscDist}
    (hp : DiscDist.StochDom p1 p2) (hq : DiscDist.StochDom q1 q2) :
    DiscDist.StochDom (DiscDist.conv p1 q1) (DiscDist.conv p2 q2) := by
  intro B
  rw [DiscDist.tail_conv_eq p1 q1 B, DiscDist.tail_conv_eq p2 q2 B]
  let f : ℕ → ℝ := fun i => if B < i then (1 : ℝ) else q2.tail (B - i)
  have hf_mono : ∀ t, f t ≤ f (t + 1) := fun t => by
    dsimp only [f]
    by_cases ht : B < t
    · have ht1 : B < t + 1 := by omega
      simp only [ht, ht1, ↓reduceIte, le_refl]
    · by_cases ht1 : B < t + 1
      · simp only [ht, ht1, ↓reduceIte]; exact q2.tail_le_one _
      · simp only [ht, ht1, ↓reduceIte]; exact q2.tail_antitone (by omega)
  have hf_bd : ∃ M : ℝ, ∀ n, f n ≤ M := ⟨1, fun n => by
    dsimp only [f]; split_ifs
    · exact le_rfl
    · exact q2.tail_le_one _⟩
  have hsum1 : Summable (fun i : ℕ => (if B < i then (1 : ℝ) else q1.tail (B - i)) * p1.pmf i) :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (by split_ifs <;> [exact zero_le_one; exact q1.tail_nonneg _]) (p1.nonneg i))
      (fun i => mul_le_of_le_one_left (p1.nonneg i) (by split_ifs <;> [exact le_rfl; exact q1.tail_le_one _]))
      p1.summable
  have hsum2 : Summable (fun i : ℕ => f i * p1.pmf i) :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (by dsimp only [f]; split_ifs <;> [exact zero_le_one; exact q2.tail_nonneg _]) (p1.nonneg i))
      (fun i => mul_le_of_le_one_left (p1.nonneg i) (by dsimp only [f]; split_ifs <;> [exact le_rfl; exact q2.tail_le_one _]))
      p1.summable
  calc (∑' i : ℕ, (if B < i then (1 : ℝ) else q1.tail (B - i)) * p1.pmf i)
      ≤ ∑' i : ℕ, f i * p1.pmf i := hsum1.tsum_le_tsum (fun i => by
          apply mul_le_mul_of_nonneg_right _ (p1.nonneg i)
          dsimp only [f]; split_ifs
          · exact le_rfl
          · exact hq (B - i)) hsum2
    _ ≤ ∑' i : ℕ, f i * p2.pmf i := DiscDist.expect_mono_of_stochDom hp f hf_mono hf_bd

theorem discDist_stochDom_conv_right (p q : DiscDist) :
    DiscDist.StochDom p (DiscDist.conv q p) := by
  intro B
  rw [DiscDist.tail_conv_eq q p B]
  have hsum : Summable (fun i : ℕ => (if B < i then (1 : ℝ) else p.tail (B - i)) * q.pmf i) :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (by split_ifs <;> [exact zero_le_one; exact p.tail_nonneg _]) (q.nonneg i))
      (fun i => mul_le_of_le_one_left (q.nonneg i) (by split_ifs <;> [exact le_rfl; exact p.tail_le_one _]))
      q.summable
  calc p.tail B = p.tail B * 1 := (mul_one _).symm
    _ = p.tail B * (∑' i : ℕ, q.pmf i) := by rw [q.sum_eq_one]
    _ = ∑' i : ℕ, p.tail B * q.pmf i := (tsum_mul_left).symm
    _ ≤ ∑' i : ℕ, (if B < i then (1 : ℝ) else p.tail (B - i)) * q.pmf i :=
        (q.summable.mul_left (p.tail B)).tsum_le_tsum (fun i => by
          apply mul_le_mul_of_nonneg_right _ (q.nonneg i)
          split_ifs
          · exact p.tail_le_one B
          · exact p.tail_antitone (Nat.sub_le B i)) hsum

theorem discDist_stochDom_conv_left (p q : DiscDist) :
    DiscDist.StochDom p (DiscDist.conv p q) := by
  rw [discDist_conv_comm]; exact discDist_stochDom_conv_right p q

theorem discDist_stochDom_iidSum_mono (ν : DiscDist) {N1 N2 : ℕ} (h : N1 ≤ N2) :
    DiscDist.StochDom (DiscDist.iidSum N1 ν) (DiscDist.iidSum N2 ν) := by
  have hEq : N2 = (N2 - N1) + N1 := by omega
  rw [hEq, ← discDist_conv_iidSum (N2 - N1) N1 ν]
  exact discDist_stochDom_conv_right (DiscDist.iidSum N1 ν) (DiscDist.iidSum (N2 - N1) ν)

theorem discDist_tail_dirac (k t : ℕ) :
    (DiscDist.dirac k).tail t = if t < k then 1 else 0 := by
  unfold DiscDist.tail DiscDist.dirac
  rw [tsum_eq_single k (fun n hn => by simp only [hn, ↓reduceIte, ite_self])]
  simp only [↓reduceIte]

theorem discDist_tail_compoundDist_eq (N X : DiscDist) (B : ℕ) :
    (compoundDist N X).tail B = ∑' n : ℕ, N.pmf n * (DiscDist.iidSum n X).tail B := by
  have hprod : Summable (fun a : ℕ × ℕ =>
      if B < a.2 then N.pmf a.1 * (DiscDist.iidSum a.1 X).pmf a.2 else 0) := by
    have hall : Summable (fun a : ℕ × ℕ => N.pmf a.1 * (DiscDist.iidSum a.1 X).pmf a.2) := by
      rw [summable_prod_of_nonneg (fun a => mul_nonneg (N.nonneg a.1) ((DiscDist.iidSum a.1 X).nonneg a.2))]
      refine ⟨fun n => by dsimp only; exact (DiscDist.iidSum n X).summable.mul_left _,
        N.summable.congr fun n => by dsimp only; rw [tsum_mul_left, (DiscDist.iidSum n X).sum_eq_one, mul_one]⟩
    exact Summable.of_nonneg_of_le
      (fun a => by split_ifs <;> [exact mul_nonneg (N.nonneg a.1) ((DiscDist.iidSum a.1 X).nonneg a.2); exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact mul_nonneg (N.nonneg a.1) ((DiscDist.iidSum a.1 X).nonneg a.2)])
      hall
  unfold DiscDist.tail compoundDist
  have hrew : (fun m : ℕ => if B < m then ∑' n : ℕ, N.pmf n * (DiscDist.iidSum n X).pmf m else 0) =
      fun m => ∑' n : ℕ, if B < m then N.pmf n * (DiscDist.iidSum n X).pmf m else 0 := by
    funext m; split_ifs
    · rfl
    · exact tsum_zero.symm
  rw [hrew, Summable.tsum_comm (f := fun n m => if B < m then N.pmf n * (DiscDist.iidSum n X).pmf m else 0) hprod]
  refine tsum_congr fun n => ?_
  have hpull : (fun m : ℕ => if B < m then N.pmf n * (DiscDist.iidSum n X).pmf m else 0) =
      fun m => N.pmf n * (if B < m then (DiscDist.iidSum n X).pmf m else 0) := by
    funext m; split_ifs <;> ring
  rw [hpull, tsum_mul_left]

-- =====================================================================
-- Section 2: `PaddedTickDom` Dynamic-Credit Calculus (`lintegral`)
-- =====================================================================

/-- Helper integral for `PaddedTickDom` avoiding anonymous `let` wrappers in goals. -/
noncomputable def paddedTailIntegral (ν : DiscDist) {α : Type} [MeasurableSpace (α × Nat)]
    (comp : ProbComp (α × Nat)) (q : Nat) (rem : α → Nat) (B : ℕ) : ℝ≥0∞ :=
  ∫⁻ r : α × Nat,
    ENNReal.ofReal (if B < q - r.2 then (1 : ℝ) else (DiscDist.iidSum (rem r.1) ν).tail (B - (q - r.2)))
    ∂𝒟[comp]

/-- **Dynamic-Credit Adapted Tick Domination (`PaddedTickDom`):**
For any `comp : ProbComp (α × Nat)` starting at tick budget `q` (with `r.2 ≤ q` on support),
padding every outcome `(a, q')` with `rem a` independent `ν`-draws produces a tail bounded by
`(iidSum N ν).tail B` for every threshold `B : ℕ`. -/
def PaddedTickDom (ν : DiscDist) {α : Type} (comp : ProbComp (α × Nat))
    (q : Nat) (rem : α → Nat) (N : Nat) : Prop :=
  (∀ r ∈ support comp, r.2 ≤ q) ∧
  ∀ B : ℕ,
    @paddedTailIntegral ν α ⊤ comp q rem B ≤ ENNReal.ofReal ((DiscDist.iidSum N ν).tail B)

theorem paddedTickDom_pure (ν : DiscDist) {α : Type} (a : α) (q : Nat) (rem : α → Nat) :
    PaddedTickDom ν (pure (a, q)) q rem (rem a) := by
  refine ⟨fun r hr => by simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact le_rfl, fun B => ?_⟩
  let _ : MeasurableSpace (α × Nat) := ⊤
  have : DiscreteMeasurableSpace (α × Nat) := ⟨fun _ => trivial⟩
  change paddedTailIntegral ν (pure (a, q)) q rem B ≤ _
  unfold paddedTailIntegral
  rw [evalDist_pure, lintegral_dirac' _ Measurable.of_discrete]
  simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, le_refl]

theorem paddedTickDom_pure_const (ν : DiscDist) {α : Type} (a : α) (q K : Nat) :
    PaddedTickDom ν (pure (a, q)) q (fun _ => K) K :=
  paddedTickDom_pure ν a q (fun _ => K)

theorem paddedTickDom_mono {ν : DiscDist} {α : Type} {comp : ProbComp (α × Nat)}
    {q N1 N2 : Nat} {rem1 rem2 : α → Nat}
    (h : PaddedTickDom ν comp q rem1 N1)
    (hrem : ∀ a, rem2 a ≤ rem1 a) (hN : N1 ≤ N2) :
    PaddedTickDom ν comp q rem2 N2 := by
  refine ⟨h.1, fun B => ?_⟩
  let _ : MeasurableSpace (α × Nat) := ⊤
  change paddedTailIntegral ν comp q rem2 B ≤ _
  have h1 : paddedTailIntegral ν comp q rem2 B ≤ paddedTailIntegral ν comp q rem1 B := by
    unfold paddedTailIntegral
    apply lintegral_mono; intro r
    apply ENNReal.ofReal_le_ofReal
    split_ifs
    · exact le_rfl
    · exact discDist_stochDom_iidSum_mono ν (hrem r.1) _
  exact h1.trans ((h.2 B).trans (ENNReal.ofReal_le_ofReal (discDist_stochDom_iidSum_mono ν hN B)))

/-- **Exact Dynamic-Credit Bind Rule (`paddedTickDom_bind`):**
Composes ANY adapted continuation `c2` whose tick budget `rem1 r.1` depends dynamically on `r.1`! -/
theorem paddedTickDom_bind {ν : DiscDist} {α β : Type}
    {c1 : ProbComp (α × Nat)} {c2 : α → Nat → ProbComp (β × Nat)}
    {q N : Nat} {rem1 : α → Nat} {rem2 : β → Nat}
    (h1 : PaddedTickDom ν c1 q rem1 N)
    (h2 : ∀ r ∈ support c1, PaddedTickDom ν (c2 r.1 r.2) r.2 rem2 (rem1 r.1)) :
    PaddedTickDom ν (do let r ← c1; c2 r.1 r.2) q rem2 N := by
  refine ⟨fun res hres => ?_, fun B => ?_⟩
  · simp only [support_bind, Set.mem_iUnion] at hres
    rcases hres with ⟨r1, hr1, hr2⟩
    exact ((h2 r1 hr1).1 res hr2).trans (h1.1 r1 hr1)
  · let _ : MeasurableSpace (α × Nat) := ⊤
    let _ : MeasurableSpace (β × Nat) := ⊤
    have : DiscreteMeasurableSpace (α × Nat) := ⟨fun _ => trivial⟩
    have : DiscreteMeasurableSpace (β × Nat) := ⟨fun _ => trivial⟩
    change paddedTailIntegral ν (do let r ← c1; c2 r.1 r.2) q rem2 B ≤ _
    unfold paddedTailIntegral
    rw [evalDist_bind_of_discrete, Measure.lintegral_bind (Measurable.of_discrete.aemeasurable) (Measurable.of_discrete.aemeasurable)]
    have hae : ∀ᵐ r1 ∂𝒟[c1],
        (∫⁻ r2 : β × Nat,
          ENNReal.ofReal (if B < q - r2.2 then (1 : ℝ) else (DiscDist.iidSum (rem2 r2.1) ν).tail (B - (q - r2.2)))
          ∂𝒟[c2 r1.1 r1.2]) ≤
        ENNReal.ofReal (if B < q - r1.2 then (1 : ℝ) else (DiscDist.iidSum (rem1 r1.1) ν).tail (B - (q - r1.2))) := by
      refine evalDist.ae_of_forall_mem_support c1 _ MeasurableSet.of_discrete fun r1 hr1 => ?_
      have hq1 : r1.2 ≤ q := h1.1 r1 hr1
      by_cases hB : B < q - r1.2
      · simp only [hB, ↓reduceIte, ENNReal.ofReal_one]
        calc (∫⁻ r2 : β × Nat, _ ∂𝒟[c2 r1.1 r1.2])
            ≤ ∫⁻ _r2 : β × Nat, (1 : ℝ≥0∞) ∂𝒟[c2 r1.1 r1.2] := by
              apply lintegral_mono; intro r2
              rw [← ENNReal.ofReal_one]; apply ENNReal.ofReal_le_ofReal
              split_ifs
              · exact le_rfl
              · exact (DiscDist.iidSum (rem2 r2.1) ν).tail_le_one _
          _ = 1 := by rw [lintegral_const, one_mul]; exact MeasureTheory.measure_univ
      · simp only [hB, ↓reduceIte]
        have hae2 : ∀ᵐ r2 ∂𝒟[c2 r1.1 r1.2],
            ENNReal.ofReal (if B < q - r2.2 then (1 : ℝ) else (DiscDist.iidSum (rem2 r2.1) ν).tail (B - (q - r2.2))) =
            ENNReal.ofReal (if B - (q - r1.2) < r1.2 - r2.2 then (1 : ℝ)
              else (DiscDist.iidSum (rem2 r2.1) ν).tail (B - (q - r1.2) - (r1.2 - r2.2))) := by
          refine evalDist.ae_of_forall_mem_support (c2 r1.1 r1.2) _ MeasurableSet.of_discrete fun r2 hr2 => ?_
          have hq2 : r2.2 ≤ r1.2 := (h2 r1 hr1).1 r2 hr2
          have hiff : B < q - r2.2 ↔ B - (q - r1.2) < r1.2 - r2.2 := by omega
          have hsub : B - (q - r2.2) = B - (q - r1.2) - (r1.2 - r2.2) := by omega
          simp only [hiff, hsub]
        rw [lintegral_congr_ae hae2]
        exact (h2 r1 hr1).2 (B - (q - r1.2))
    exact (lintegral_mono_ae hae).trans (h1.2 B)

/-- Non-tick-consuming random prefix (e.g., `drawPsiCoords`, `drawFlagPairs`). -/
theorem paddedTickDom_bind_const {ν : DiscDist} {α β : Type}
    {d : ProbComp α} {f : α → ProbComp (β × Nat)}
    {q N : Nat} {rem : β → Nat}
    (hf : ∀ x ∈ support d, PaddedTickDom ν (f x) q rem N) :
    PaddedTickDom ν (do let x ← d; f x) q rem N := by
  refine ⟨fun r hr => ?_, fun B => ?_⟩
  · simp only [support_bind, Set.mem_iUnion] at hr
    rcases hr with ⟨x, hx, hr⟩
    exact (hf x hx).1 r hr
  · let _ : MeasurableSpace α := ⊤
    let _ : MeasurableSpace (β × Nat) := ⊤
    have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
    have : DiscreteMeasurableSpace (β × Nat) := ⟨fun _ => trivial⟩
    change paddedTailIntegral ν (do let x ← d; f x) q rem B ≤ _
    unfold paddedTailIntegral
    rw [evalDist_bind_of_discrete, Measure.lintegral_bind (Measurable.of_discrete.aemeasurable) (Measurable.of_discrete.aemeasurable)]
    have hae : ∀ᵐ x ∂𝒟[d],
        (∫⁻ r : β × Nat,
          ENNReal.ofReal (if B < q - r.2 then (1 : ℝ) else (DiscDist.iidSum (rem r.1) ν).tail (B - (q - r.2)))
          ∂𝒟[f x]) ≤ ENNReal.ofReal ((DiscDist.iidSum N ν).tail B) :=
      evalDist.ae_of_forall_mem_support d _ MeasurableSet.of_discrete fun x hx => (hf x hx).2 B
    calc (∫⁻ x : α, _ ∂𝒟[d])
        ≤ ∫⁻ _x : α, ENNReal.ofReal ((DiscDist.iidSum N ν).tail B) ∂𝒟[d] := lintegral_mono_ae hae
      _ = ENNReal.ofReal ((DiscDist.iidSum N ν).tail B) := by
          rw [lintegral_const, MeasureTheory.measure_univ, mul_one]

/-- Pure post-mapping on the value component preserves `PaddedTickDom`. -/
theorem paddedTickDom_map_fst {ν : DiscDist} {α β : Type}
    {comp : ProbComp (α × Nat)} {g : α → β}
    {q N : Nat} {rem : β → Nat}
    (h : PaddedTickDom ν comp q (fun a => rem (g a)) N) :
    PaddedTickDom ν ((fun r => (g r.1, r.2)) <$> comp) q rem N := by
  have hEq : ((fun r => (g r.1, r.2)) <$> comp) = (do let r ← comp; pure (g r.1, r.2)) := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hEq]
  exact paddedTickDom_bind (c2 := fun a q' => pure (g a, q')) h fun r _ => paddedTickDom_pure ν (g r.1) r.2 rem

/-- **Exact Shift Rule (`paddedTickDom_add_const`):**
Adding `+ K` extra independent `ν`-draws to BOTH post-credit `rem` AND total budget `N` preserves `PaddedTickDom`! -/
theorem paddedTickDom_add_const {ν : DiscDist} {α : Type}
    {comp : ProbComp (α × Nat)} {q N : Nat} {rem : α → Nat}
    (h : PaddedTickDom ν comp q rem N) (K : Nat) :
    PaddedTickDom ν comp q (fun a => rem a + K) (N + K) := by
  refine ⟨h.1, fun B => ?_⟩
  let _ : MeasurableSpace (α × Nat) := ⊤
  have : DiscreteMeasurableSpace (α × Nat) := ⟨fun _ => trivial⟩
  change paddedTailIntegral ν comp q (fun a => rem a + K) B ≤ _
  unfold paddedTailIntegral
  set dK := DiscDist.iidSum K ν
  -- Rewrite LHS integrand as `∑' j, ENNReal.ofReal (dK.pmf j * (if B - j < q - r.2 ...))`!
  have hpt : ∀ r : α × Nat,
      ENNReal.ofReal (if B < q - r.2 then (1 : ℝ) else (DiscDist.iidSum (rem r.1 + K) ν).tail (B - (q - r.2))) =
      ∑' j : ℕ, ENNReal.ofReal (dK.pmf j) *
        ENNReal.ofReal (if B < j then (1 : ℝ)
          else if B - j < q - r.2 then (1 : ℝ)
          else (DiscDist.iidSum (rem r.1) ν).tail (B - j - (q - r.2))) := by
    intro r
    have hsplit : (if B < q - r.2 then (1 : ℝ) else (DiscDist.iidSum (rem r.1 + K) ν).tail (B - (q - r.2))) =
        ∑' j : ℕ, (if B < j then (1 : ℝ)
          else if B - j < q - r.2 then (1 : ℝ)
          else (DiscDist.iidSum (rem r.1) ν).tail (B - j - (q - r.2))) * dK.pmf j := by
      by_cases hB : B < q - r.2
      · simp only [hB, ↓reduceIte]
        have hall1 : ∀ j : ℕ, (if B < j then (1 : ℝ) else if B - j < q - r.2 then (1 : ℝ) else
            (DiscDist.iidSum (rem r.1) ν).tail (B - j - (q - r.2))) * dK.pmf j = dK.pmf j := fun j => by
          by_cases hj : B < j
          · simp only [hj, ↓reduceIte, one_mul]
          · have hlt : B - j < q - r.2 := by omega
            simp only [hj, hlt, ↓reduceIte, one_mul]
        simp_rw [hall1]; exact dK.sum_eq_one.symm
      · simp only [hB, ↓reduceIte]
        rw [Nat.add_comm (rem r.1) K, ← discDist_conv_iidSum K (rem r.1) ν,
            DiscDist.tail_conv_eq dK (DiscDist.iidSum (rem r.1) ν) (B - (q - r.2))]
        refine tsum_congr fun j => ?_
        congr 1
        by_cases hj : B < j
        · have hj2 : B - (q - r.2) < j := by omega
          simp only [hj, hj2, ↓reduceIte]
        · by_cases hlt : B - j < q - r.2
          · have hj2 : B - (q - r.2) < j := by omega
            simp only [hj, hlt, hj2, ↓reduceIte]
          · have hj2 : ¬(B - (q - r.2) < j) := by omega
            have hsub : B - (q - r.2) - j = B - j - (q - r.2) := by omega
            simp only [hj, hlt, hj2, hsub, ↓reduceIte]
    have hsum : Summable (fun j : ℕ => (if B < j then (1 : ℝ)
        else if B - j < q - r.2 then (1 : ℝ)
        else (DiscDist.iidSum (rem r.1) ν).tail (B - j - (q - r.2))) * dK.pmf j) :=
      Summable.of_nonneg_of_le
        (fun j => mul_nonneg (by split_ifs <;> [exact zero_le_one; exact zero_le_one; exact (DiscDist.iidSum _ ν).tail_nonneg _]) (dK.nonneg j))
        (fun j => mul_le_of_le_one_left (dK.nonneg j) (by split_ifs <;> [exact le_rfl; exact le_rfl; exact (DiscDist.iidSum _ ν).tail_le_one _]))
        dK.summable
    rw [hsplit, ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg
      (by split_ifs <;> [exact zero_le_one; exact zero_le_one; exact (DiscDist.iidSum _ ν).tail_nonneg _]) (dK.nonneg j)) hsum]
    refine tsum_congr fun j => ?_
    rw [mul_comm, ENNReal.ofReal_mul (dK.nonneg j)]
  simp_rw [hpt]
  rw [lintegral_tsum (fun j => Measurable.of_discrete.aemeasurable)]
  have hrhs : ENNReal.ofReal ((DiscDist.iidSum (N + K) ν).tail B) =
      ∑' j : ℕ, ENNReal.ofReal (dK.pmf j) *
        ENNReal.ofReal (if B < j then (1 : ℝ) else (DiscDist.iidSum N ν).tail (B - j)) := by
    rw [Nat.add_comm N K, ← discDist_conv_iidSum K N ν,
        DiscDist.tail_conv_eq dK (DiscDist.iidSum N ν) B]
    have hsum : Summable (fun j : ℕ => (if B < j then (1 : ℝ) else (DiscDist.iidSum N ν).tail (B - j)) * dK.pmf j) :=
      Summable.of_nonneg_of_le
        (fun j => mul_nonneg (by split_ifs <;> [exact zero_le_one; exact (DiscDist.iidSum N ν).tail_nonneg _]) (dK.nonneg j))
        (fun j => mul_le_of_le_one_left (dK.nonneg j) (by split_ifs <;> [exact le_rfl; exact (DiscDist.iidSum N ν).tail_le_one _]))
        dK.summable
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg
      (by split_ifs <;> [exact zero_le_one; exact (DiscDist.iidSum N ν).tail_nonneg _]) (dK.nonneg j)) hsum]
    refine tsum_congr fun j => ?_
    rw [mul_comm, ENNReal.ofReal_mul (dK.nonneg j)]
  rw [hrhs]
  refine tsum_le_tsum fun j => ?_
  rw [lintegral_const_mul _ Measurable.of_discrete]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hj : B < j
  · simp only [hj, ↓reduceIte, ENNReal.ofReal_one, lintegral_const, one_mul, MeasureTheory.measure_univ, le_refl]
  · simp only [hj, ↓reduceIte]
    exact h.2 (B - j)

/-- Direct `Pr{...}[B < q - r.2]` extraction from `PaddedTickDom`. -/
theorem prEvent_ticks_gt_of_paddedTickDom {ν : DiscDist} {α : Type}
    {comp : ProbComp (α × Nat)} {q N : Nat} {rem : α → Nat}
    (h : PaddedTickDom ν comp q rem N) (B : ℕ) :
    Pr{let r ← comp}[B < q - r.2] ≤ ENNReal.ofReal ((DiscDist.iidSum N ν).tail B) := by
  let _ : MeasurableSpace (α × Nat) := ⊤
  have : DiscreteMeasurableSpace (α × Nat) := ⟨fun _ => trivial⟩
  rw [prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
  refine le_trans ?_ (h.2 B)
  change _ ≤ paddedTailIntegral ν comp q rem B
  unfold paddedTailIntegral
  apply lintegral_mono; intro r
  by_cases hB : B < q - r.2
  · have hmem : r ∈ ({r : α × Nat | B < q - r.2} : Set (α × Nat)) := hB
    simp only [Set.indicator_of_mem hmem, Pi.one_apply, hB, ↓reduceIte, ENNReal.ofReal_one, le_refl]
  · have hnmem : r ∉ ({r : α × Nat | B < q - r.2} : Set (α × Nat)) := hB
    simp only [Set.indicator_of_notMem hnmem, zero_le]

-- =====================================================================
-- Section 3: Exact `klein1DCondDomDist` Construction, Moments & Renewal
-- =====================================================================

/-- Mixture `(1 - c) * dirac 0 + c * geom1Dist (1 - r)` (`0 ≤ c ≤ 1`, `0 ≤ r < 1`):
- `pmf 0 = 1 - c`, `pmf (k + 1) = c * (1 - r) * r^k`,
- `tail k = c * r^k`,
- `expect = c / (1 - r)`, `variance = c * (1 + r - c) / (1 - r)^2`. -/
noncomputable def scaledTailDist (c r : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : DiscDist where
  pmf := fun n => match n with | 0 => 1 - c | k + 1 => c * (1 - r) * r ^ k
  nonneg := fun n => by
    cases n with
    | zero => linarith only [hc1]
    | succ k => exact mul_nonneg (mul_nonneg hc0 (by linarith only [hr1])) (pow_nonneg hr0 k)
  summable := by
    rw [← summable_nat_add_iff 1]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left (c * (1 - r))
  sum_eq_one := by
    have hs : Summable (fun n : ℕ => match n with | 0 => 1 - c | k + 1 => c * (1 - r) * r ^ k) := by
      rw [← summable_nat_add_iff 1]
      exact (summable_geometric_of_lt_one hr0 hr1).mul_left (c * (1 - r))
    rw [hs.tsum_eq_zero_add]
    simp only [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have hne : 1 - r ≠ 0 := by linarith only [hr1]
    field_simp [hne]; ring

theorem scaledTailDist_tail {c r : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (t : ℕ) : (scaledTailDist c r hc0 hc1 hr0 hr1).tail t = c * r ^ t := by
  have hp0 : 0 < 1 - r := by linarith only [hr1]
  have hp1 : 1 - r ≤ 1 := by linarith only [hr0]
  have hpmf : ∀ n : ℕ, t < n →
      (scaledTailDist c r hc0 hc1 hr0 hr1).pmf n = c * (geom1Dist (1 - r) hp0 hp1).pmf n := by
    intro n hn
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero _)
    | succ k =>
      simp only [scaledTailDist, geom1Dist, sub_sub_cancel]; ring
  unfold DiscDist.tail
  have hcongr : (fun n : ℕ => if t < n then (scaledTailDist c r hc0 hc1 hr0 hr1).pmf n else 0) =
      fun n => c * (if t < n then (geom1Dist (1 - r) hp0 hp1).pmf n else 0) := by
    funext n; split_ifs with hn
    · exact hpmf n hn
    · ring
  rw [hcongr, tsum_mul_left]
  change c * (geom1Dist (1 - r) hp0 hp1).tail t = c * r ^ t
  rw [geom1Dist_tail hp0 hp1 t, sub_sub_cancel]

theorem scaledTailDist_moments {c r : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (scaledTailDist c r hc0 hc1 hr0 hr1).HasFiniteSecondMoment ∧
    (scaledTailDist c r hc0 hc1 hr0 hr1).expect = c / (1 - r) ∧
    (scaledTailDist c r hc0 hc1 hr0 hr1).variance = c * (1 + r - c) / (1 - r) ^ 2 := by
  have hp0 : 0 < 1 - r := by linarith only [hr1]
  have hp1 : 1 - r ≤ 1 := by linarith only [hr0]
  set g := geom1Dist (1 - r) hp0 hp1
  obtain ⟨hg2, hge, hgv⟩ := geom1Dist_moments hp0 hp1
  have hmul_pmf : ∀ n : ℕ, n ≠ 0 →
      (scaledTailDist c r hc0 hc1 hr0 hr1).pmf n = c * g.pmf n := by
    intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ k => simp only [scaledTailDist, g, geom1Dist, sub_sub_cancel]; ring
  have hrew2 : (fun n : ℕ => (n : ℝ) ^ 2 * (scaledTailDist c r hc0 hc1 hr0 hr1).pmf n) =
      fun n : ℕ => c * ((n : ℝ) ^ 2 * g.pmf n) := by
    funext n; cases n with
    | zero => simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero]
    | succ k => rw [hmul_pmf (k + 1) (Nat.succ_ne_zero k)]; ring
  have hrew1 : (fun n : ℕ => (n : ℝ) * (scaledTailDist c r hc0 hc1 hr0 hr1).pmf n) =
      fun n : ℕ => c * ((n : ℝ) * g.pmf n) := by
    funext n; cases n with
    | zero => simp only [Nat.cast_zero, zero_mul, mul_zero]
    | succ k => rw [hmul_pmf (k + 1) (Nat.succ_ne_zero k)]; ring
  have h2 : (scaledTailDist c r hc0 hc1 hr0 hr1).HasFiniteSecondMoment := by
    unfold DiscDist.HasFiniteSecondMoment; rw [hrew2]; exact hg2.mul_left c
  have hexp : (scaledTailDist c r hc0 hc1 hr0 hr1).expect = c / (1 - r) := by
    unfold DiscDist.expect; rw [hrew1, tsum_mul_left]
    change c * g.expect = _; rw [hge]; ring
  have hgsec : g.secondMoment = (1 + r) / (1 - r) ^ 2 := by
    have hv := g.variance_eq_secondMoment_sub_sq hg2
    rw [hgv, hge] at hv
    have hne : 1 - r ≠ 0 := hp0.ne'
    have hsub : 1 - (1 - r) = r := by ring
    rw [hsub] at hv; field_simp [hne] at hv ⊢; linarith only [hv]
  have hsec : (scaledTailDist c r hc0 hc1 hr0 hr1).secondMoment = c * (1 + r) / (1 - r) ^ 2 := by
    unfold DiscDist.secondMoment; rw [hrew2, tsum_mul_left]
    change c * g.secondMoment = _; rw [hgsec]; ring
  refine ⟨h2, hexp, ?_⟩
  rw [(scaledTailDist c r hc0 hc1 hr0 hr1).variance_eq_secondMoment_sub_sq h2, hsec, hexp]
  have hne : 1 - r ≠ 0 := hp0.ne'
  field_simp [hne]

/-- Exact `2 * X` pushforward of a `DiscDist` (`pmf (2k) = d.pmf k`, odd = `0`). -/
noncomputable def scale2Dist (d : DiscDist) : DiscDist where
  pmf := fun m => if m % 2 = 0 then d.pmf (m / 2) else 0
  nonneg := fun m => by split_ifs <;> [exact d.nonneg _; exact le_rfl]
  summable := by
    let f : ℕ → ℕ := fun k => 2 * k
    have hf : Function.Injective f := fun a b hab => by dsimp only [f] at hab; omega
    have hext : (fun m => if m % 2 = 0 then d.pmf (m / 2) else 0) = Function.extend f d.pmf 0 := by
      funext m; split_ifs with h
      · have hfeq : f (m / 2) = m := by dsimp only [f]; omega
        conv_rhs => rw [← hfeq]; rw [hf.extend_apply]
      · rw [Function.extend_apply' _ _ _ (by rintro ⟨k, rfl⟩; dsimp only [f] at h; omega)]; rfl
    rw [hext]
    exact (hf.summable_iff (fun m hm => by rw [Function.extend_apply' _ _ _ hm]; rfl)).mp
      (d.summable.congr fun k => (hf.extend_apply d.pmf 0 k).symm)
  sum_eq_one := by
    let f : ℕ → ℕ := fun k => 2 * k
    have hf : Function.Injective f := fun a b hab => by dsimp only [f] at hab; omega
    have hext : (fun m => if m % 2 = 0 then d.pmf (m / 2) else 0) = Function.extend f d.pmf 0 := by
      funext m; split_ifs with h
      · have hfeq : f (m / 2) = m := by dsimp only [f]; omega
        conv_rhs => rw [← hfeq]; rw [hf.extend_apply]
      · rw [Function.extend_apply' _ _ _ (by rintro ⟨k, rfl⟩; dsimp only [f] at h; omega)]; rfl
    rw [hext, tsum_extend_zero hf]; exact d.sum_eq_one

theorem scale2Dist_tail (d : DiscDist) (t : ℕ) : (scale2Dist d).tail t = d.tail (t / 2) := by
  let f : ℕ → ℕ := fun k => 2 * k
  have hf : Function.Injective f := fun a b hab => by dsimp only [f] at hab; omega
  have hext : (fun m => if t < m then (scale2Dist d).pmf m else 0) =
      Function.extend f (fun k => if t / 2 < k then d.pmf k else 0) 0 := by
    funext m; dsimp only [scale2Dist]
    by_cases hev : m % 2 = 0
    · have hfeq : f (m / 2) = m := by dsimp only [f]; omega
      conv_rhs => rw [← hfeq]; rw [hf.extend_apply]
      have hiff : t < m ↔ t / 2 < m / 2 := by omega
      simp only [hev, hiff, ↓reduceIte]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨k, rfl⟩; dsimp only [f] at hev; omega)]
      simp only [hev, ↓reduceIte, ite_self]; rfl
  unfold DiscDist.tail; rw [hext, tsum_extend_zero hf]

theorem scale2Dist_moments {d : DiscDist} (h2 : d.HasFiniteSecondMoment) :
    (scale2Dist d).HasFiniteSecondMoment ∧
    (scale2Dist d).expect = 2 * d.expect ∧
    (scale2Dist d).variance = 4 * d.variance := by
  let f : ℕ → ℕ := fun k => 2 * k
  have hf : Function.Injective f := fun a b hab => by dsimp only [f] at hab; omega
  have hpush : ∀ φ : ℕ → ℝ, (fun m => φ m * (scale2Dist d).pmf m) =
      Function.extend f (fun k => φ (2 * k) * d.pmf k) 0 := fun φ => by
    funext m; dsimp only [scale2Dist]
    by_cases hev : m % 2 = 0
    · have hfeq : f (m / 2) = m := by dsimp only [f]; omega
      conv_rhs => rw [← hfeq]; rw [hf.extend_apply]
      simp only [hev, ↓reduceIte]
      dsimp only [f] at hfeq
      rw [hfeq]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨k, rfl⟩; dsimp only [f] at hev; omega)]
      simp only [hev, ↓reduceIte, mul_zero]; rfl
  have hs2 : (scale2Dist d).HasFiniteSecondMoment := by
    unfold DiscDist.HasFiniteSecondMoment; rw [hpush (fun m => (m : ℝ) ^ 2)]
    refine (hf.summable_iff (fun m hm => by rw [Function.extend_apply' _ _ _ hm]; rfl)).mp ?_
    refine ((h2.mul_left 4).congr fun k => ?_)
    dsimp only [Function.comp_apply]
    rw [hf.extend_apply]; push_cast; ring
  have hexp : (scale2Dist d).expect = 2 * d.expect := by
    unfold DiscDist.expect; rw [hpush (fun m => (m : ℝ)), tsum_extend_zero hf]
    have hrew : (fun k : ℕ => ((2 * k : ℕ) : ℝ) * d.pmf k) = fun k : ℕ => 2 * ((k : ℝ) * d.pmf k) := by
      funext k; push_cast; ring
    rw [hrew, tsum_mul_left]
  have hsec : (scale2Dist d).secondMoment = 4 * d.secondMoment := by
    unfold DiscDist.secondMoment; rw [hpush (fun m => (m : ℝ) ^ 2), tsum_extend_zero hf]
    have hrew : (fun k : ℕ => ((2 * k : ℕ) : ℝ) ^ 2 * d.pmf k) = fun k : ℕ => 4 * ((k : ℝ) ^ 2 * d.pmf k) := by
      funext k; push_cast; ring
    rw [hrew, tsum_mul_left]
  refine ⟨hs2, hexp, ?_⟩
  rw [(scale2Dist d).variance_eq_secondMoment_sub_sq hs2, d.variance_eq_secondMoment_sub_sq h2, hsec, hexp]
  ring

/-- `Geom_0(p)` on `{0, 1, 2, ...}` (`pmf k = p * (1 - p)^k`), matching `scaledTailDist (1 - p) (1 - p)`. -/
noncomputable def geom0Dist (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) : DiscDist :=
  scaledTailDist (1 - p) (1 - p) (by linarith only [hp1]) (by linarith only [hp0])
    (by linarith only [hp1]) (by linarith only [hp0])

/-- Exact renewal decomposition of `compoundDist (geom0Dist p) D`:
`(conv A (compoundDist (geom0Dist p) R)).tail B = p * A.tail B + (1 - p) * (conv R (conv A (compoundDist (geom0Dist p) R))).tail B`! -/
theorem compound_geom0_renewal {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (A R : DiscDist) (B : ℕ) :
    let tot := DiscDist.conv A (compoundDist (geom0Dist p hp0 hp1) R)
    tot.tail B = p * A.tail B + (1 - p) * (DiscDist.conv R tot).tail B := by
  intro tot
  set g0 := geom0Dist p hp0 hp1
  -- Key identity: `compoundDist g0 R` has `pmf` = `p * (dirac 0).pmf + (1 - p) * (conv R (compoundDist g0 R)).pmf`!
  have htail_comp : ∀ t : ℕ, (compoundDist g0 R).tail t =
      p * (DiscDist.dirac 0).tail t + (1 - p) * (DiscDist.conv R (compoundDist g0 R)).tail t := fun t => by
    rw [discDist_tail_compoundDist_eq g0 R t]
    have hsum : Summable (fun n : ℕ => g0.pmf n * (DiscDist.iidSum n R).tail t) :=
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (g0.nonneg n) ((DiscDist.iidSum n R).tail_nonneg t))
        (fun n => mul_le_of_le_one_right (g0.nonneg n) ((DiscDist.iidSum n R).tail_le_one t))
        g0.summable
    rw [hsum.tsum_eq_zero_add]
    have h0 : g0.pmf 0 = p := by dsimp only [g0, geom0Dist, scaledTailDist]; ring
    rw [h0]
    congr 1
    have hsucc : ∀ n : ℕ, g0.pmf (n + 1) = (1 - p) * g0.pmf n := fun n => by
      cases n with
      | zero => dsimp only [g0, geom0Dist, scaledTailDist]; ring
      | succ k => dsimp only [g0, geom0Dist, scaledTailDist]; rw [pow_succ]; ring
    have hrew : (fun n : ℕ => g0.pmf (n + 1) * (DiscDist.iidSum (n + 1) R).tail t) =
        fun n => (1 - p) * (g0.pmf n * (DiscDist.conv R (DiscDist.iidSum n R)).tail t) := by
      funext n; rw [hsucc n]; change _ = (1 - p) * (g0.pmf n * (DiscDist.iidSum (n + 1) R).tail t); ring
    rw [hrew, tsum_mul_left]; congr 1
    -- Show `∑' n, g0.pmf n * (conv R (iidSum n R)).tail t = (conv R (compoundDist g0 R)).tail t`!
    rw [DiscDist.tail_conv_eq R (compoundDist g0 R) t]
    simp_rw [DiscDist.tail_conv_eq R _ t, discDist_tail_compoundDist_eq g0 R]
    have hprod : Summable (fun a : ℕ × ℕ =>
        g0.pmf a.1 * ((if t < a.2 then (1 : ℝ) else (DiscDist.iidSum a.1 R).tail (t - a.2)) * R.pmf a.2)) := by
      have hall := g0.summable.mul_of_nonneg R.summable g0.nonneg R.nonneg
      exact Summable.of_nonneg_of_le
        (fun a => mul_nonneg (g0.nonneg a.1) (mul_nonneg (by split_ifs <;> [exact zero_le_one; exact (DiscDist.iidSum a.1 R).tail_nonneg _]) (R.nonneg a.2)))
        (fun a => by
          have h1 : (if t < a.2 then (1 : ℝ) else (DiscDist.iidSum a.1 R).tail (t - a.2)) * R.pmf a.2 ≤ R.pmf a.2 :=
            mul_le_of_le_one_left (R.nonneg a.2) (by split_ifs <;> [exact le_rfl; exact (DiscDist.iidSum a.1 R).tail_le_one _])
          exact mul_le_mul_of_nonneg_left h1 (g0.nonneg a.1))
        hall
    have hpull : ∀ n : ℕ, g0.pmf n * (∑' i : ℕ, (if t < i then (1 : ℝ) else (DiscDist.iidSum n R).tail (t - i)) * R.pmf i) =
        ∑' i : ℕ, g0.pmf n * ((if t < i then (1 : ℝ) else (DiscDist.iidSum n R).tail (t - i)) * R.pmf i) :=
      fun n => (tsum_mul_left).symm
    simp_rw [hpull]
    rw [← Summable.tsum_comm (f := fun n i => g0.pmf n * ((if t < i then (1 : ℝ) else (DiscDist.iidSum n R).tail (t - i)) * R.pmf i)) hprod]
    refine tsum_congr fun i => ?_
    by_cases hi : t < i
    · simp only [hi, ↓reduceIte, one_mul, tsum_mul_right, g0.sum_eq_one]
    · simp only [hi, ↓reduceIte]
      have hr : (fun n : ℕ => g0.pmf n * ((DiscDist.iidSum n R).tail (t - i) * R.pmf i)) =
          fun n => (g0.pmf n * (DiscDist.iidSum n R).tail (t - i)) * R.pmf i := by funext n; ring
      rw [hr, tsum_mul_right]
  -- Now lift `htail_comp` through `conv A ·` via `tail_conv_eq`!
  have hcomm : DiscDist.conv R tot = DiscDist.conv A (DiscDist.conv R (compoundDist g0 R)) := by
    dsimp only [tot]; rw [← discDist_conv_assoc, discDist_conv_comm R A, discDist_conv_assoc]
  rw [hcomm]
  dsimp only [tot]
  rw [DiscDist.tail_conv_eq A (compoundDist g0 R) B,
      DiscDist.tail_conv_eq A (DiscDist.conv R (compoundDist g0 R)) B]
  have hA0 : A.tail B = (DiscDist.conv A (DiscDist.dirac 0)).tail B := by rw [discDist_conv_dirac_zero_right]
  rw [hA0, DiscDist.tail_conv_eq A (DiscDist.dirac 0) B]
  have hsumD : Summable (fun i : ℕ => (if B < i then (1 : ℝ) else (DiscDist.dirac 0).tail (B - i)) * A.pmf i) :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (by split_ifs <;> [exact zero_le_one; exact (DiscDist.dirac 0).tail_nonneg _]) (A.nonneg i))
      (fun i => mul_le_of_le_one_left (A.nonneg i) (by split_ifs <;> [exact le_rfl; exact (DiscDist.dirac 0).tail_le_one _]))
      A.summable
  have hsumR : Summable (fun i : ℕ => (if B < i then (1 : ℝ) else (DiscDist.conv R (compoundDist g0 R)).tail (B - i)) * A.pmf i) :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (by split_ifs <;> [exact zero_le_one; exact (DiscDist.conv R _).tail_nonneg _]) (A.nonneg i))
      (fun i => mul_le_of_le_one_left (A.nonneg i) (by split_ifs <;> [exact le_rfl; exact (DiscDist.conv R _).tail_le_one _]))
      A.summable
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hsumD.mul_left p).tsum_add (hsumR.mul_left (1 - p))]
  refine tsum_congr fun i => ?_
  by_cases hi : B < i
  · simp only [hi, ↓reduceIte]; ring
  · simp only [hi, ↓reduceIte, htail_comp (B - i)]; ring

/-- Dominating VN extra-steps (`k ≥ 3`) on a REJECTING (`K_vn` even) attempt: `2 * Y` (`E = 8/9, Var = 176/81`). -/
noncomputable def vnEvenExtraDom : DiscDist :=
  scale2Dist (scaledTailDist (1 / 3) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- Dominating VN extra-steps (`k ≥ 3`) on an ACCEPTING (`K_vn` odd) attempt: `1 + 2 * Z` (`E = 4/3, Var = 1`). -/
noncomputable def vnOddExtraDom : DiscDist :=
  DiscDist.conv (DiscDist.dirac 1)
    (scale2Dist (scaledTailDist (1 / 8) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)))

theorem vnEvenExtraDom_tail (t : ℕ) :
    vnEvenExtraDom.tail t = (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (t / 2) := by
  unfold vnEvenExtraDom
  rw [scale2Dist_tail, scaledTailDist_tail]

theorem vnOddExtraDom_tail (t : ℕ) :
    vnOddExtraDom.tail t = if t = 0 then 1 else (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ ((t - 1) / 2) := by
  unfold vnOddExtraDom
  rw [DiscDist.tail_conv_eq]
  rw [tsum_eq_single 1 (fun i hi => by simp only [DiscDist.dirac, hi, ↓reduceIte, mul_zero])]
  simp only [DiscDist.dirac, ↓reduceIte, mul_one]
  cases t with
  | zero => simp only [Nat.zero_lt_one, ↓reduceIte]
  | succ k =>
    have hnot : ¬(k + 1 < 1) := by omega
    simp only [hnot, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, scale2Dist_tail, scaledTailDist_tail]

/-- Dominating tick distribution for ONE rejected attempt (`acc = false`). -/
noncomputable def klein1DRejDomDist : DiscDist :=
  DiscDist.conv (DiscDist.dirac 7)
    (DiscDist.conv (geom1Dist (63 / 100) (by norm_num) (by norm_num))
      (compoundDist vnEvenExtraDom divStepTickDist))

/-- Dominating tick distribution for ONE accepted attempt (`acc = true`). -/
noncomputable def klein1DAccDomDist : DiscDist :=
  DiscDist.conv (DiscDist.dirac 7)
    (DiscDist.conv (geom1Dist (63 / 100) (by norm_num) (by norm_num))
      (compoundDist vnOddExtraDom divStepTickDist))

/-- **Master Single-Coordinate Dominating Tick Distribution (`klein1DCondDomDist`):**
Exact decoupled conditional-attempt model (`E ≤ 30`, `Var ≤ 550`, `HasFiniteSecondMoment`)! -/
noncomputable def klein1DCondDomDist : DiscDist :=
  DiscDist.conv klein1DAccDomDist
    (compoundDist (geom0Dist (3929 / 10000) (by norm_num) (by norm_num)) klein1DRejDomDist)

theorem klein1DCondDomDist_renewal (B : ℕ) :
    klein1DCondDomDist.tail B =
      (3929 / 10000 : ℝ) * klein1DAccDomDist.tail B +
      (1 - 3929 / 10000 : ℝ) * (DiscDist.conv klein1DRejDomDist klein1DCondDomDist).tail B :=
  compound_geom0_renewal (by norm_num) (by norm_num) klein1DAccDomDist klein1DRejDomDist B

theorem klein1DAccDomDist_stochDom_step :
    DiscDist.StochDom klein1DAccDomDist (DiscDist.conv klein1DRejDomDist klein1DCondDomDist) := by
  unfold klein1DCondDomDist
  rw [← discDist_conv_assoc, discDist_conv_comm klein1DRejDomDist klein1DAccDomDist, discDist_conv_assoc]
  exact discDist_stochDom_conv_left klein1DAccDomDist _

/-- **Certified Moment Bounds for `klein1DCondDomDist` (`E ≤ 30`, `Var ≤ 550`):**
Zero `Real.exp`, pure rational arithmetic! -/
theorem klein1DCondDomDist_bounds :
    klein1DCondDomDist.HasFiniteSecondMoment ∧
    klein1DCondDomDist.expect ≤ 30 ∧
    klein1DCondDomDist.variance ≤ 550 := by
  obtain ⟨h7_2, h7_e, h7_v⟩ := dirac_moments 7
  obtain ⟨h1_2, h1_e, h1_v⟩ := dirac_moments 1
  obtain ⟨hge_2, hge_e, hge_v⟩ := geom1Dist_moments (p := (63 / 100 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨hdv_2, hdv_e, hdv_v⟩ := divStepTickDist_moments
  -- `vnEvenExtraDom`
  obtain ⟨hev0_2, hev0_e, hev0_v⟩ := scaledTailDist_moments (c := (1 / 3 : ℝ)) (r := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hev1_2, hev1_e, hev1_v⟩ := scale2Dist_moments hev0_2
  have hev_2 : vnEvenExtraDom.HasFiniteSecondMoment := hev1_2
  have hev_e : vnEvenExtraDom.expect = 8 / 9 := by
    unfold vnEvenExtraDom; rw [hev1_e, hev0_e]; norm_num
  have hev_v : vnEvenExtraDom.variance = 176 / 81 := by
    unfold vnEvenExtraDom; rw [hev1_v, hev0_v]; norm_num
  -- `vnOddExtraDom`
  obtain ⟨hod0_2, hod0_e, hod0_v⟩ := scaledTailDist_moments (c := (1 / 8 : ℝ)) (r := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hod1_2, hod1_e, hod1_v⟩ := scale2Dist_moments hod0_2
  have hod_2 : vnOddExtraDom.HasFiniteSecondMoment := DiscDist.conv_hasFiniteSecondMoment h1_2 hod1_2
  have hod_e : vnOddExtraDom.expect = 4 / 3 := by
    unfold vnOddExtraDom; rw [DiscDist.expect_conv h1_2 hod1_2, h1_e, hod1_e, hod0_e]; norm_num
  have hod_v : vnOddExtraDom.variance = 1 := by
    unfold vnOddExtraDom; rw [DiscDist.variance_conv h1_2 hod1_2, h1_v, hod1_v, hod0_v]; norm_num
  -- `klein1DRejDomDist`
  obtain ⟨hcev_2, hcev_e, hcev_v⟩ := compoundDist_moments hev_2 hdv_2
  have hrej_in2 := DiscDist.conv_hasFiniteSecondMoment hge_2 hcev_2
  have hrej_2 : klein1DRejDomDist.HasFiniteSecondMoment := DiscDist.conv_hasFiniteSecondMoment h7_2 hrej_in2
  have hrej_e : klein1DRejDomDist.expect =
      7 + 1 / (63 / 100 : ℝ) + (8 / 9 : ℝ) * (1 + 2 * (1024 / 1023 : ℝ)) := by
    unfold klein1DRejDomDist
    rw [DiscDist.expect_conv h7_2 hrej_in2, DiscDist.expect_conv hge_2 hcev_2,
        h7_e, hge_e, hcev_e, hev_e, hdv_e]
    ring
  have hrej_v : klein1DRejDomDist.variance =
      (1 - 63 / 100 : ℝ) / (63 / 100 : ℝ) ^ 2 +
      ((8 / 9 : ℝ) * (4 * ((1 / 1024 : ℝ) / (1023 / 1024 : ℝ) ^ 2)) +
        (176 / 81 : ℝ) * (1 + 2 * (1024 / 1023 : ℝ)) ^ 2) := by
    unfold klein1DRejDomDist
    rw [DiscDist.variance_conv h7_2 hrej_in2, DiscDist.variance_conv hge_2 hcev_2,
        h7_v, hge_v, hcev_v, hev_e, hev_v, hdv_e, hdv_v]
    ring
  -- `klein1DAccDomDist`
  obtain ⟨hcod_2, hcod_e, hcod_v⟩ := compoundDist_moments hod_2 hdv_2
  have hacc_in2 := DiscDist.conv_hasFiniteSecondMoment hge_2 hcod_2
  have hacc_2 : klein1DAccDomDist.HasFiniteSecondMoment := DiscDist.conv_hasFiniteSecondMoment h7_2 hacc_in2
  have hacc_e : klein1DAccDomDist.expect =
      7 + 1 / (63 / 100 : ℝ) + (4 / 3 : ℝ) * (1 + 2 * (1024 / 1023 : ℝ)) := by
    unfold klein1DAccDomDist
    rw [DiscDist.expect_conv h7_2 hacc_in2, DiscDist.expect_conv hge_2 hcod_2,
        h7_e, hge_e, hcod_e, hod_e, hdv_e]
    ring
  have hacc_v : klein1DAccDomDist.variance =
      (1 - 63 / 100 : ℝ) / (63 / 100 : ℝ) ^ 2 +
      ((4 / 3 : ℝ) * (4 * ((1 / 1024 : ℝ) / (1023 / 1024 : ℝ) ^ 2)) +
        (1 : ℝ) * (1 + 2 * (1024 / 1023 : ℝ)) ^ 2) := by
    unfold klein1DAccDomDist
    rw [DiscDist.variance_conv h7_2 hacc_in2, DiscDist.variance_conv hge_2 hcod_2,
        h7_v, hge_v, hcod_v, hod_e, hod_v, hdv_e, hdv_v]
    ring
  -- `geom0Dist (3929/10000)` + final `klein1DCondDomDist`
  set g0 := geom0Dist (3929 / 10000) (by norm_num) (by norm_num)
  obtain ⟨hg0_2', hg0_e', hg0_v'⟩ := scaledTailDist_moments
    (c := 1 - 3929 / 10000) (r := 1 - 3929 / 10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hg0_2 : g0.HasFiniteSecondMoment := hg0_2'
  have hg0_e : g0.expect = (1 - 3929 / 10000 : ℝ) / (1 - (1 - 3929 / 10000)) := hg0_e'
  have hg0_v : g0.variance = (1 - 3929 / 10000 : ℝ) * (1 + (1 - 3929 / 10000) - (1 - 3929 / 10000)) / (1 - (1 - 3929 / 10000)) ^ 2 := hg0_v'
  obtain ⟨hcr_2, hcr_e, hcr_v⟩ := compoundDist_moments hg0_2 hrej_2
  have htot_2 : klein1DCondDomDist.HasFiniteSecondMoment := DiscDist.conv_hasFiniteSecondMoment hacc_2 hcr_2
  refine ⟨htot_2, ?_, ?_⟩
  · unfold klein1DCondDomDist
    change (DiscDist.conv klein1DAccDomDist (compoundDist g0 klein1DRejDomDist)).expect ≤ 30
    rw [DiscDist.expect_conv hacc_2 hcr_2, hacc_e, hcr_e, hg0_e, hrej_e]
    norm_num
  · unfold klein1DCondDomDist
    change (DiscDist.conv klein1DAccDomDist (compoundDist g0 klein1DRejDomDist)).variance ≤ 550
    rw [DiscDist.variance_conv hacc_2 hcr_2, hacc_v, hcr_v, hg0_e, hg0_v, hrej_e, hrej_v]
    norm_num

/-- **Master Chebyshev Tail Bound for `N`-Step `PaddedTickDom klein1DCondDomDist`:**
For any `N ≥ 1` and `B ≥ (21 / 20) * (N * 30)`, `Pr[B < q - r.2] ≤ 400 * 550 / (N * 30²)`. -/
theorem prEvent_ticks_gt_chebyshev_cap {α : Type} {comp : ProbComp (α × Nat)}
    {q N B : Nat} {rem : α → Nat}
    (hN : 1 ≤ N) (hB : (21 / 20 : ℝ) * ((N : ℝ) * 30) ≤ (B : ℝ))
    (hdom : PaddedTickDom klein1DCondDomDist comp q rem N) :
    Pr{let r ← comp}[B < q - r.2] ≤
      ENNReal.ofReal (400 * (550 : ℝ) / ((N : ℝ) * (30 : ℝ) ^ 2)) := by
  obtain ⟨h2, hmean, hvar⟩ := klein1DCondDomDist_bounds
  have hiid2 := DiscDist.iidSum_hasFiniteSecondMoment N h2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hiidM : (DiscDist.iidSum N klein1DCondDomDist).expect ≤ (N : ℝ) * 30 := by
    rw [DiscDist.expect_iidSum N h2]; exact mul_le_mul_of_nonneg_left hmean hNpos.le
  have hiidV : (DiscDist.iidSum N klein1DCondDomDist).variance ≤ (N : ℝ) * 550 := by
    rw [DiscDist.variance_iidSum N h2]; exact mul_le_mul_of_nonneg_left hvar hNpos.le
  have hcap := DiscDist.chebyshev_global_cap (DiscDist.iidSum N klein1DCondDomDist) hiid2
    (by positivity : (0 : ℝ) < (N : ℝ) * 30) hiidM hiidV
  rw [DiscDist.chebyshev_cap_formula hN (by norm_num : (0 : ℝ) < 30)] at hcap
  have htail : (DiscDist.iidSum N klein1DCondDomDist).tail B ≤
      (DiscDist.iidSum N klein1DCondDomDist).tailReal ((21 / 20 : ℝ) * ((N : ℝ) * 30)) := by
    rw [DiscDist.tail_eq_tailReal]
    unfold DiscDist.tailReal
    refine ((DiscDist.iidSum N klein1DCondDomDist).summable_tailReal (B : ℝ)).tsum_le_tsum (fun n => ?_)
      ((DiscDist.iidSum N klein1DCondDomDist).summable_tailReal _)
    by_cases hn : (B : ℝ) < (n : ℝ)
    · have h2' : (21 / 20 : ℝ) * ((N : ℝ) * 30) < (n : ℝ) := lt_of_le_of_lt hB hn
      simp only [hn, h2', ↓reduceIte, le_refl]
    · simp only [hn, ↓reduceIte]
      split_ifs
      · exact (DiscDist.iidSum N klein1DCondDomDist).nonneg n
      · exact le_rfl
  exact (prEvent_ticks_gt_of_paddedTickDom hdom B).trans (ENNReal.ofReal_le_ofReal (htail.trans hcap))

-- =====================================================================
-- Section 4: `convTail` Calculus, `twoGeomDist`, `finite_abel_dom` & `topLintegral`
-- =====================================================================

/-- Tail-function predicate: antitone and valued in `[0, 1]`. -/
def IsTailFn (f : ℕ → ℝ) : Prop :=
  (∀ B, 0 ≤ f B) ∧ (∀ B, f B ≤ 1) ∧ ∀ B1 B2, B1 ≤ B2 → f B2 ≤ f B1

theorem isTailFn_tail (d : DiscDist) : IsTailFn d.tail :=
  ⟨d.tail_nonneg, d.tail_le_one, fun _ _ h => d.tail_antitone h⟩

theorem isTailFn_zero : IsTailFn (fun _ => (0 : ℝ)) :=
  ⟨fun _ => le_rfl, fun _ => zero_le_one, fun _ _ _ => le_rfl⟩

theorem isTailFn_convex {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hsum : c1 + c2 = 1)
    {f1 f2 : ℕ → ℝ} (hf1 : IsTailFn f1) (hf2 : IsTailFn f2) :
    IsTailFn (fun t => c1 * f1 t + c2 * f2 t) :=
  ⟨fun t => add_nonneg (mul_nonneg hc1 (hf1.1 t)) (mul_nonneg hc2 (hf2.1 t)),
   fun t => by
     have h1 : c1 * f1 t ≤ c1 := mul_le_of_le_one_right hc1 (hf1.2.1 t)
     have h2 : c2 * f2 t ≤ c2 := mul_le_of_le_one_right hc2 (hf2.2.1 t)
     linarith only [h1, h2, hsum],
   fun t1 t2 hle => add_le_add (mul_le_mul_of_nonneg_left (hf1.2.2 t1 t2 hle) hc1)
     (mul_le_mul_of_nonneg_left (hf2.2.2 t1 t2 hle) hc2)⟩

/-- Convolving a discrete tick distribution `d` with a remaining tail function `f`. -/
noncomputable def convTail (d : DiscDist) (f : ℕ → ℝ) (B : ℕ) : ℝ :=
  ∑' i : ℕ, (if B < i then (1 : ℝ) else f (B - i)) * d.pmf i

theorem convTail_summable (d : DiscDist) {f : ℕ → ℝ} (hf : IsTailFn f) (B : ℕ) :
    Summable (fun i : ℕ => (if B < i then (1 : ℝ) else f (B - i)) * d.pmf i) :=
  Summable.of_nonneg_of_le
    (fun i => mul_nonneg (by split_ifs <;> [exact zero_le_one; exact hf.1 _]) (d.nonneg i))
    (fun i => mul_le_of_le_one_left (d.nonneg i) (by split_ifs <;> [exact le_rfl; exact hf.2.1 _]))
    d.summable

theorem convTail_tail (d q : DiscDist) (B : ℕ) :
    convTail d q.tail B = (DiscDist.conv d q).tail B :=
  (DiscDist.tail_conv_eq d q B).symm

theorem convTail_dirac (c : ℕ) (f : ℕ → ℝ) (B : ℕ) :
    convTail (DiscDist.dirac c) f B = if B < c then 1 else f (B - c) := by
  unfold convTail DiscDist.dirac
  rw [tsum_eq_single c (fun i hi => by simp only [hi, ↓reduceIte, mul_zero])]
  simp only [↓reduceIte, mul_one]

theorem convTail_isTailFn (d : DiscDist) {f : ℕ → ℝ} (hf : IsTailFn f) :
    IsTailFn (convTail d f) := by
  refine ⟨fun B => tsum_nonneg fun i =>
      mul_nonneg (by split_ifs <;> [exact zero_le_one; exact hf.1 _]) (d.nonneg i),
    fun B => by
      calc convTail d f B ≤ ∑' i : ℕ, d.pmf i :=
            (convTail_summable d hf B).tsum_le_tsum (fun i =>
              mul_le_of_le_one_left (d.nonneg i) (by split_ifs <;> [exact le_rfl; exact hf.2.1 _])) d.summable
        _ = 1 := d.sum_eq_one,
    fun B1 B2 hle => (convTail_summable d hf B2).tsum_le_tsum (fun i =>
      mul_le_mul_of_nonneg_right (by
        by_cases h2 : B2 < i
        · simp only [h2, show B1 < i by omega, ↓reduceIte, le_refl]
        · by_cases h1 : B1 < i
          · simp only [h1, h2, ↓reduceIte]; exact hf.2.1 _
          · simp only [h1, h2, ↓reduceIte]; exact hf.2.2 _ _ (by omega)) (d.nonneg i))
      (convTail_summable d hf B1)⟩

theorem convTail_mono_dist {d1 d2 : DiscDist} (hd : DiscDist.StochDom d1 d2)
    {f : ℕ → ℝ} (hf : IsTailFn f) (B : ℕ) : convTail d1 f B ≤ convTail d2 f B :=
  DiscDist.expect_mono_of_stochDom hd (fun i => if B < i then 1 else f (B - i))
    (fun t => by
      by_cases ht : B < t
      · simp only [ht, show B < t + 1 by omega, ↓reduceIte, le_refl]
      · by_cases ht1 : B < t + 1
        · simp only [ht, ht1, ↓reduceIte]; exact hf.2.1 _
        · simp only [ht, ht1, ↓reduceIte]; exact hf.2.2 _ _ (by omega))
    ⟨1, fun _ => by split_ifs <;> [exact le_rfl; exact hf.2.1 _]⟩

theorem convTail_ge_self (d : DiscDist) {f : ℕ → ℝ} (hf : IsTailFn f) (B : ℕ) :
    f B ≤ convTail d f B := by
  have hdom : DiscDist.StochDom (DiscDist.dirac 0) d := fun t => by
    rw [discDist_tail_dirac]; simp only [Nat.not_lt_zero, ↓reduceIte]; exact d.tail_nonneg t
  have h0 : convTail (DiscDist.dirac 0) f B = f B := by
    rw [convTail_dirac]; simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  rw [← h0]; exact convTail_mono_dist hdom hf B

theorem convTail_conv (d1 d2 : DiscDist) {f : ℕ → ℝ} (hf : IsTailFn f) (B : ℕ) :
    convTail d1 (convTail d2 f) B = convTail (DiscDist.conv d1 d2) f B := by
  let F : ℕ → ℝ := fun k => if B < k then 1 else f (B - k)
  have hF0 : ∀ n, 0 ≤ F n := fun n => by dsimp only [F]; split_ifs <;> [exact zero_le_one; exact hf.1 _]
  have hsum : Summable (fun a : ℕ × ℕ => F (a.1 + a.2) * (d1.pmf a.1 * d2.pmf a.2)) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (hF0 _) (mul_nonneg (d1.nonneg a.1) (d2.nonneg a.2)))
      (fun a => mul_le_of_le_one_left (mul_nonneg (d1.nonneg a.1) (d2.nonneg a.2))
        (by dsimp only [F]; split_ifs <;> [exact le_rfl; exact hf.2.1 _]))
      (d1.summable.mul_of_nonneg d2.summable d1.nonneg d2.nonneg)
  symm; change (∑' k : ℕ, F k * (DiscDist.conv d1 d2).pmf k) = _
  rw [DiscDist.tsum_conv_eq_double F hF0 hsum]
  refine tsum_congr fun i => ?_
  by_cases hi : B < i
  · simp only [hi, ↓reduceIte, one_mul]
    have hall : ∀ j : ℕ, F (i + j) * (d1.pmf i * d2.pmf j) = d1.pmf i * d2.pmf j := fun j => by
      dsimp only [F]; simp only [show B < i + j by omega, ↓reduceIte, one_mul]
    simp_rw [hall]; rw [tsum_mul_left, d2.sum_eq_one, mul_one]
  · simp only [hi, ↓reduceIte]; unfold convTail; rw [mul_comm, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    dsimp only [F]
    by_cases hj : B - i < j
    · simp only [hj, show B < i + j by omega, ↓reduceIte]; ring
    · simp only [hj, show ¬(B < i + j) by omega, show B - (i + j) = B - i - j by omega, ↓reduceIte]; ring

theorem convTail_compoundDist_eq (N X : DiscDist) {f : ℕ → ℝ} (hf : IsTailFn f) (B : ℕ) :
    convTail (compoundDist N X) f B =
      ∑' n : ℕ, N.pmf n * convTail (DiscDist.iidSum n X) f B := by
  let F : ℕ → ℝ := fun m => if B < m then 1 else f (B - m)
  have hall : Summable (fun a : ℕ × ℕ => N.pmf a.1 * (DiscDist.iidSum a.1 X).pmf a.2) := by
    rw [summable_prod_of_nonneg (fun a => mul_nonneg (N.nonneg a.1) ((DiscDist.iidSum a.1 X).nonneg a.2))]
    exact ⟨fun n => by dsimp only; exact (DiscDist.iidSum n X).summable.mul_left _,
      N.summable.congr fun n => by dsimp only; rw [tsum_mul_left, (DiscDist.iidSum n X).sum_eq_one, mul_one]⟩
  have hprod : Summable (fun a : ℕ × ℕ => F a.2 * (N.pmf a.1 * (DiscDist.iidSum a.1 X).pmf a.2)) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (by dsimp only [F]; split_ifs <;> [exact zero_le_one; exact hf.1 _])
        (mul_nonneg (N.nonneg a.1) ((DiscDist.iidSum a.1 X).nonneg a.2)))
      (fun a => mul_le_of_le_one_left (mul_nonneg (N.nonneg a.1) ((DiscDist.iidSum a.1 X).nonneg a.2))
        (by dsimp only [F]; split_ifs <;> [exact le_rfl; exact hf.2.1 _])) hall
  unfold convTail compoundDist
  change (∑' m : ℕ, F m * ∑' n : ℕ, N.pmf n * (DiscDist.iidSum n X).pmf m) = _
  simp_rw [← tsum_mul_left]
  rw [Summable.tsum_comm (f := fun n m => F m * (N.pmf n * (DiscDist.iidSum n X).pmf m)) hprod]
  refine tsum_congr fun n => ?_
  rw [show (fun m : ℕ => F m * (N.pmf n * (DiscDist.iidSum n X).pmf m)) =
      fun m => N.pmf n * (F m * (DiscDist.iidSum n X).pmf m) by funext m; ring, tsum_mul_left]

theorem discDist_conv_dirac_add (a b : ℕ) :
    DiscDist.conv (DiscDist.dirac a) (DiscDist.dirac b) = DiscDist.dirac (a + b) := by
  apply discDist_ext; intro k
  change (∑ i ∈ Finset.range (k + 1), (if i = a then (1 : ℝ) else 0) * (if k - i = b then 1 else 0)) =
    if k = a + b then 1 else 0
  by_cases ha : a ≤ k
  · rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, one_mul, show k - a = b ↔ k = a + b by omega]
    · intro i _ hia; simp only [hia, ↓reduceIte, zero_mul]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · simp only [show k ≠ a + b by omega, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi => by
      have := Finset.mem_range.mp hi; simp only [show i ≠ a by omega, ↓reduceIte, zero_mul]

theorem telescoping_Ico_sum (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (g i - g (i + 1))) = g a - g b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]; ring

/-- Exact 2-tick geometric distribution `2 * Geom_1(1023/1024)` for `klein1DBernK`. -/
noncomputable def twoGeomDist : DiscDist :=
  scale2Dist (geom1Dist (1023 / 1024) (by norm_num) (by norm_num))

theorem conv_dirac_one_twoGeomDist :
    DiscDist.conv (DiscDist.dirac 1) twoGeomDist = divStepTickDist := by
  apply discDist_ext; intro m
  change (∑ i ∈ Finset.range (m + 1), (if i = 1 then (1 : ℝ) else 0) * twoGeomDist.pmf (m - i)) =
    divStepTickDist.pmf m
  rcases m with _ | _ | _ | k
  · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, zero_ne_one, ↓reduceIte,
      zero_mul, divStepTickDist, ge_iff_le, show ¬(3 ≤ 0) by decide, false_and]
  · rw [Finset.sum_eq_single 1 (fun i _ hi => by simp only [hi, ↓reduceIte, zero_mul])
      (fun h => absurd (Finset.mem_range.mpr (by decide)) h)]
    simp only [↓reduceIte, one_mul, twoGeomDist, scale2Dist, Nat.sub_self, Nat.zero_mod,
      Nat.zero_div, geom1Dist, divStepTickDist, ge_iff_le, show ¬(3 ≤ 1) by decide, false_and]
  · rw [Finset.sum_eq_single 1 (fun i _ hi => by simp only [hi, ↓reduceIte, zero_mul])
      (fun h => absurd (Finset.mem_range.mpr (by decide)) h)]
    simp only [↓reduceIte, one_mul, twoGeomDist, scale2Dist, show ¬((2 - 1) % 2 = 0) by decide,
      divStepTickDist, ge_iff_le, show ¬(3 ≤ 2) by decide, false_and]
  · rw [Finset.sum_eq_single 1 (fun i _ hi => by simp only [hi, ↓reduceIte, zero_mul])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
    simp only [↓reduceIte, one_mul, twoGeomDist, scale2Dist, divStepTickDist, ge_iff_le,
      show 3 ≤ k + 3 by omega, true_and]

theorem divStepTickDist_ge_dirac_one :
    DiscDist.StochDom (DiscDist.dirac 1) divStepTickDist := fun t => by
  rw [discDist_tail_dirac]
  by_cases ht : t < 1
  · have ht0 : t = 0 := by omega
    subst ht0; simp only [Nat.zero_lt_one, ↓reduceIte]
    have hsum : divStepTickDist.tail 0 = ∑' m : ℕ, divStepTickDist.pmf m :=
      tsum_congr fun m => by
        cases m with
        | zero => simp only [Nat.lt_irrefl, ↓reduceIte, divStepTickDist, ge_iff_le, show ¬(3 ≤ 0) by decide, false_and]
        | succ _ => simp only [Nat.zero_lt_succ, ↓reduceIte]
    rw [hsum, divStepTickDist.sum_eq_one]
  · simp only [ht, ↓reduceIte]; exact divStepTickDist.tail_nonneg t

theorem twoGeomDist_renewal_convTail {f : ℕ → ℝ} (hf : IsTailFn f) (B : ℕ) :
    convTail twoGeomDist f B =
      (1023 / 1024 : ℝ) * (if B < 2 then 1 else f (B - 2)) +
      (1 / 1024 : ℝ) * (if B < 2 then 1 else convTail twoGeomDist f (B - 2)) := by
  have hpmf : ∀ m : ℕ, twoGeomDist.pmf m =
      (1023 / 1024 : ℝ) * (DiscDist.dirac 2).pmf m +
      (1 / 1024 : ℝ) * (DiscDist.conv (DiscDist.dirac 2) twoGeomDist).pmf m := fun m => by
    have hconv2 : (DiscDist.conv (DiscDist.dirac 2) twoGeomDist).pmf m =
        if 2 ≤ m then twoGeomDist.pmf (m - 2) else 0 := by
      change (∑ i ∈ Finset.range (m + 1), (if i = 2 then (1 : ℝ) else 0) * twoGeomDist.pmf (m - i)) = _
      by_cases hm : 2 ≤ m
      · simp only [hm, ↓reduceIte]
        rw [Finset.sum_eq_single 2 (fun i _ hi => by simp only [hi, ↓reduceIte, zero_mul])
          (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
        simp only [↓reduceIte, one_mul]
      · simp only [hm, ↓reduceIte]
        exact Finset.sum_eq_zero fun i hi => by
          have := Finset.mem_range.mp hi; simp only [show i ≠ 2 by omega, ↓reduceIte, zero_mul]
    rw [hconv2]
    rcases m with _ | _ | _ | k
    · simp only [twoGeomDist, scale2Dist, geom1Dist, DiscDist.dirac, Nat.zero_mod, ↓reduceIte,
        Nat.zero_div, show (0 : ℕ) ≠ 2 by decide, show ¬(2 ≤ 0) by decide, mul_zero, add_zero]
    · simp only [twoGeomDist, scale2Dist, geom1Dist, DiscDist.dirac, show ¬(1 % 2 = 0) by decide,
        ↓reduceIte, show (1 : ℕ) ≠ 2 by decide, show ¬(2 ≤ 1) by decide, mul_zero, add_zero]
    · simp only [twoGeomDist, scale2Dist, geom1Dist, DiscDist.dirac, show (2 : ℕ) % 2 = 0 by decide,
        show (2 : ℕ) / 2 = 1 by decide, ↓reduceIte, pow_zero, mul_one, le_refl, Nat.sub_self,
        Nat.zero_div, mul_zero, add_zero]
    · simp only [DiscDist.dirac, show k + 3 ≠ 2 by omega, show 2 ≤ k + 3 by omega, ↓reduceIte,
        mul_zero, zero_add, twoGeomDist, scale2Dist]
      by_cases hev : (k + 3) % 2 = 0
      · simp only [hev, show (k + 3 - 2) % 2 = 0 by omega, ↓reduceIte,
          show (k + 3) / 2 = (k + 3 - 2) / 2 + 1 by omega]
        cases hq : (k + 3 - 2) / 2 with
        | zero => omega
        | succ r => simp only [geom1Dist, pow_succ]; ring
      · simp only [hev, show ¬((k + 3 - 2) % 2 = 0) by omega, ↓reduceIte, mul_zero]
  have h1 : convTail twoGeomDist f B =
      (1023 / 1024 : ℝ) * convTail (DiscDist.dirac 2) f B +
      (1 / 1024 : ℝ) * convTail (DiscDist.conv (DiscDist.dirac 2) twoGeomDist) f B := by
    unfold convTail
    rw [← tsum_mul_left, ← tsum_mul_left,
        ← ((convTail_summable (DiscDist.dirac 2) hf B).mul_left _).tsum_add
          ((convTail_summable (DiscDist.conv (DiscDist.dirac 2) twoGeomDist) hf B).mul_left _)]
    exact tsum_congr fun m => by rw [hpmf m]; ring
  rw [h1, ← convTail_conv (DiscDist.dirac 2) twoGeomDist hf B, convTail_dirac, convTail_dirac]

/-- Un-normalized finite-support stochastic domination via `DiscDist.expect_mono_of_stochDom`. -/
theorem finite_abel_dom {M : ℕ} {w : ℕ → ℝ} {W : ℝ} {d : DiscDist}
    (hw : ∀ k < M, 0 ≤ w k) (hW : (∑ k ∈ Finset.range M, w k) = W)
    (htail : ∀ t : ℕ, (∑ k ∈ Finset.range M, if t < k then w k else 0) ≤ W * d.tail t)
    {f : ℕ → ℝ} (hmono : ∀ t, f t ≤ f (t + 1)) (hbd : ∃ C : ℝ, ∀ n, f n ≤ C) :
    (∑ k ∈ Finset.range M, w k * f k) ≤ W * ∑' n : ℕ, f n * d.pmf n := by
  have hW_nn : 0 ≤ W := by rw [← hW]; exact Finset.sum_nonneg fun k hk => hw k (Finset.mem_range.mp hk)
  rcases eq_or_lt_of_le hW_nn with hW0 | hWpos
  · have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun k hk => hw k (Finset.mem_range.mp hk)).mp (hW.trans hW0.symm)
    rw [Finset.sum_eq_zero fun k hk => by rw [hall0 k hk, zero_mul], ← hW0, zero_mul]
  · let p : DiscDist := {
      pmf := fun k => if k < M then w k / W else 0
      nonneg := fun k => by
        by_cases hk : k < M
        · simp only [hk, ↓reduceIte]; exact div_nonneg (hw k hk) hWpos.le
        · simp only [hk, ↓reduceIte]; exact le_rfl
      summable := summable_of_ne_finset_zero (s := Finset.range M) fun k hk => by
        simp only [show ¬(k < M) from fun h => hk (Finset.mem_range.mpr h), ↓reduceIte]
      sum_eq_one := by
        rw [tsum_eq_sum (s := Finset.range M) fun k hk => by
          simp only [show ¬(k < M) from fun h => hk (Finset.mem_range.mpr h), ↓reduceIte]]
        have hcongr : ∑ k ∈ Finset.range M, (if k < M then w k / W else 0) = ∑ k ∈ Finset.range M, w k / W :=
          Finset.sum_congr rfl fun k hk => by simp only [Finset.mem_range.mp hk, ↓reduceIte]
        rw [hcongr, ← Finset.sum_div, hW, div_self hWpos.ne'] }
    have hdom : DiscDist.StochDom p d := fun t => by
      unfold DiscDist.tail
      rw [tsum_eq_sum (s := Finset.range M) fun k hk => by
        simp only [p, show ¬(k < M) from fun h => hk (Finset.mem_range.mpr h), ↓reduceIte, ite_self]]
      have hcongr : ∑ k ∈ Finset.range M, (if t < k then p.pmf k else 0) =
          (∑ k ∈ Finset.range M, if t < k then w k else 0) / W := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k hk => by
          simp only [p, Finset.mem_range.mp hk, ↓reduceIte]; split_ifs <;> simp only [zero_div]
      rw [hcongr, div_le_iff₀ hWpos, mul_comm]; exact htail t
    have hexp := DiscDist.expect_mono_of_stochDom hdom f hmono hbd
    have hlhs : (∑' n : ℕ, f n * p.pmf n) = (∑ k ∈ Finset.range M, w k * f k) / W := by
      rw [tsum_eq_sum (s := Finset.range M) fun k hk => by
        simp only [p, show ¬(k < M) from fun h => hk (Finset.mem_range.mpr h), ↓reduceIte, mul_zero],
        Finset.sum_div]
      exact Finset.sum_congr rfl fun k hk => by simp only [p, Finset.mem_range.mp hk, ↓reduceIte]; ring
    rw [hlhs, div_le_iff₀ hWpos, mul_comm] at hexp; exact hexp

/-- Discrete `⊤`-measurable expectation of `ENNReal.ofReal (f x)` under `c : ProbComp α`. -/
noncomputable def topLintegral {α : Type} (c : ProbComp α) (f : α → ℝ) : ℝ≥0∞ :=
  @lintegral α ⊤ (@evalDist _ _ _ ⊤ c) (fun x => ENNReal.ofReal (f x))

theorem card_bv64 : (Finset.univ : Finset (BitVec 64)).card = 2 ^ 64 := by
  have hbij : (Finset.univ : Finset (BitVec 64)).card = (Finset.range (2 ^ 64)).card :=
    Finset.card_bij (fun u _ => u.toNat) (fun u _ => Finset.mem_range.mpr u.isLt)
      (fun _ _ _ _ h => BitVec.eq_of_toNat_eq h)
      (fun m hm => ⟨BitVec.ofNat 64 m, Finset.mem_univ _, by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]⟩)
  rw [hbij, Finset.card_range]

theorem card_filter_add_not {α : Type} [DecidableEq α] (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter fun x => ¬P x).card = s.card := by
  have hdisj : Disjoint (s.filter P) (s.filter fun x => ¬P x) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

theorem bv64_lt_card {n : ℕ} (hn : n < 2 ^ 64) :
    (Finset.univ.filter (fun u : BitVec 64 => u.toNat < n)).card = n := by
  have hbij : (Finset.univ.filter (fun u : BitVec 64 => u.toNat < n)).card = (Finset.range n).card :=
    Finset.card_bij (fun u _ => u.toNat)
      (fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h => BitVec.eq_of_toNat_eq h)
      (fun m hm => ⟨BitVec.ofNat 64 m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Finset.mem_range.mp hm; omega)]
        exact Finset.mem_range.mp hm⟩,
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := Finset.mem_range.mp hm; omega)]⟩)
  rw [hbij, Finset.card_range]

theorem topLintegral_pure {α : Type} (x : α) (f : α → ℝ) :
    topLintegral (pure x : ProbComp α) f = ENNReal.ofReal (f x) := by
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  change (∫⁻ r : α, ENNReal.ofReal (f r) ∂𝒟[(pure x : ProbComp α)]) = _
  rw [evalDist_pure, lintegral_dirac' _ Measurable.of_discrete]

theorem topLintegral_bind {α β : Type} (c : ProbComp α) (k : α → ProbComp β) (f : β → ℝ) :
    topLintegral (c >>= k) f =
      @lintegral α ⊤ (@evalDist _ _ _ ⊤ c) (fun x => topLintegral (k x) f) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  change (∫⁻ r : β, ENNReal.ofReal (f r) ∂𝒟[c >>= k]) = _
  rw [evalDist_bind_of_discrete,
      Measure.lintegral_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  rfl

theorem topLintegral_le_one {α : Type} (c : ProbComp α) {f : α → ℝ} (hf : ∀ x, f x ≤ 1) :
    topLintegral c f ≤ 1 := by
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  calc (∫⁻ r : α, ENNReal.ofReal (f r) ∂𝒟[c])
      ≤ ∫⁻ _r : α, (1 : ℝ≥0∞) ∂𝒟[c] := lintegral_mono fun r => by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hf r)
    _ = 1 := by rw [lintegral_const, one_mul]; exact MeasureTheory.measure_univ

theorem topLintegral_mono_support {α : Type} (c : ProbComp α) (f g : α → ℝ)
    (h : ∀ x ∈ support c, f x ≤ g x) : topLintegral c f ≤ topLintegral c g := by
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  exact lintegral_mono_ae (evalDist.ae_of_forall_mem_support c _ MeasurableSet.of_discrete
    fun x hx => ENNReal.ofReal_le_ofReal (h x hx))

theorem topLintegral_bind_le {α β : Type} (c : ProbComp α) (k : α → ProbComp β)
    (f : β → ℝ) (g : α → ℝ) (h : ∀ x ∈ support c, topLintegral (k x) f ≤ ENNReal.ofReal (g x)) :
    topLintegral (c >>= k) f ≤ topLintegral c g := by
  rw [topLintegral_bind]
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  exact lintegral_mono_ae (evalDist.ae_of_forall_mem_support c _ MeasurableSet.of_discrete h)

theorem topLintegral_bv64_ofReal (f : BitVec 64 → ℝ) (hf : ∀ w, 0 ≤ f w) :
    topLintegral ($ᵗ BitVec 64 : ProbComp (BitVec 64)) f =
      ENNReal.ofReal ((∑ w : BitVec 64, f w) / (2 : ℝ) ^ 64) := by
  let _ : MeasurableSpace (BitVec 64) := ⊤
  have : DiscreteMeasurableSpace (BitVec 64) := ⟨fun _ => trivial⟩
  change (∫⁻ w : BitVec 64, ENNReal.ofReal (f w) ∂𝒟[($ᵗ BitVec 64 : ProbComp (BitVec 64))]) = _
  rw [lintegral_fintype]
  have hsing : ∀ w : BitVec 64, 𝒟[($ᵗ BitVec 64 : ProbComp (BitVec 64))] {w} =
      ENNReal.ofReal (1 / (2 : ℝ) ^ 64) := fun w => by
    rw [SampleableType.evalDist_uniformSample_singleton w,
        show Fintype.card (BitVec 64) = 2 ^ 64 by rw [← Finset.card_univ, card_bv64],
        one_div, ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64),
        show ((2 ^ 64 : Nat) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ 64) by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_cast]
  simp_rw [hsing, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun w _ => hf w),
      ← ENNReal.ofReal_mul (Finset.sum_nonneg fun w _ => hf w), mul_one_div]

theorem topLintegral_bv64_ite (P : BitVec 64 → Prop) [DecidablePred P]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    topLintegral ($ᵗ BitVec 64 : ProbComp (BitVec 64)) (fun w => if P w then a else b) =
      ENNReal.ofReal ((((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ 64) * a +
        (1 - ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ 64) * b) := by
  rw [topLintegral_bv64_ofReal _ (fun w => by split_ifs <;> [exact ha; exact hb])]
  apply congrArg ENNReal.ofReal
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcomp := card_filter_add_not (Finset.univ : Finset (BitVec 64)) P
  rw [card_bv64] at hcomp
  have hcast : ((Finset.univ.filter fun w : BitVec 64 => ¬P w).card : ℝ) =
      (2 : ℝ) ^ 64 - ((Finset.univ.filter P).card : ℝ) := by
    have hR : ((Finset.univ.filter P).card : ℝ) + ((Finset.univ.filter fun w : BitVec 64 => ¬P w).card : ℝ) =
        (2 : ℝ) ^ 64 := by exact_mod_cast hcomp
    linarith only [hR]
  have h264 : (2 : ℝ) ^ 64 ≠ 0 := by positivity
  rw [hcast, sub_mul, add_div, sub_div, mul_div_right_comm, mul_div_right_comm,
      mul_div_right_comm, div_self h264]; ring

end Submission.Tower
