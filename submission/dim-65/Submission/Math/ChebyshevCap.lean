module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Rational Chebyshev Global Attempt-Budget Cap & Adapted Stochastic Domination (`ChebyshevCap`)

Pure rational (ZERO `Real.exp`!) formalization of the `B6` global weighted-tick budget cap:
1. **Discrete `ℕ`-Valued Distributions (`DiscDist`)**:
   - Probability mass function `pmf : ℕ → ℝ`, tail `tail d t = Pr[X > t]`,
     real-threshold tail `tailReal d B = Pr[X > B]`, expectation `expect d`,
     second moment `secondMoment d`, and variance `variance d`.
2. **3-Line Rational Chebyshev Global Cap (`chebyshev_global_cap`, `chebyshev_disc_cap_general`)**:
   - For any `DiscDist` `d` with finite second moment, `d.expect ≤ E` (`0 < E`), `d.variance ≤ V`:
     `d.tailReal ((21 / 20 : ℝ) * E) ≤ V / ((1 / 20 : ℝ) * E) ^ 2` (i.e. `Pr[X > 1.05 E] ≤ Var / (0.05 E)²`).
   - Also proves the abstract finite-sum / `Finset` version (`chebyshev_finset_cap`) for direct
     use on finite probability spaces / truncated `OracleComp` trees.
3. **Stochastic Domination & Abel Summation (`expect_mono_of_stochDom`)**:
   - `StochDom p q` (`∀ t, p.tail t ≤ q.tail t`) implies `E_p[f] ≤ E_q[f]` for every bounded
     monotone `f : ℕ → ℝ`.
4. **Exact i.i.d. Convolution Moments (`conv`, `iidSum`)**:
   - `expect (iidSum N ν) = N * expect ν` and `variance (iidSum N ν) = N * variance ν`.
5. **Adapted (History-Dependent) Sum Stochastic Domination (`adapted_step_stochDom`,
   `AdaptedDom`, `chebyshev_adapted_global_cap`)**:
   - Handles non-independent coordinates inside Klein (where center `c_j` depends arbitrarily
     on prior sampled coordinates `z_{j+1..k-1}`, prime `p`, and trial index!): if each step's
     conditional tick distribution is stochastically dominated by a fixed `ν`, then the total
     tick sum over `N` adapted steps is stochastically dominated by `iidSum N ν`, yielding
     `Pr[∑ T_i > 1.05 * N * E₁] ≤ (N * V₁) / (0.05 * N * E₁)²` with ZERO `Real.exp`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Quot.sound, Classical.choice]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

@[expose] public section

namespace Submission.Math.ChebyshevCap

open scoped BigOperators
open Finset

/-! ## Section 1: Discrete `ℕ`-Valued Probability Distributions -/

/-- A discrete probability distribution on `ℕ` represented by its real PMF. -/
structure DiscDist where
  pmf : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ pmf n
  summable : Summable pmf
  sum_eq_one : (∑' n, pmf n) = 1

namespace DiscDist

/-- Upper tail probability `Pr[X > t]`. -/
noncomputable def tail (d : DiscDist) (t : ℕ) : ℝ :=
  ∑' n : ℕ, if t < n then d.pmf n else 0

/-- Upper tail probability `Pr[X > B]` for a real threshold `B`. -/
noncomputable def tailReal (d : DiscDist) (B : ℝ) : ℝ :=
  ∑' n : ℕ, if B < (n : ℝ) then d.pmf n else 0

/-- First moment `E[X] = ∑' n, n * p(n)`. -/
noncomputable def expect (d : DiscDist) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * d.pmf n

/-- Second moment `E[X²] = ∑' n, n² * p(n)`. -/
noncomputable def secondMoment (d : DiscDist) : ℝ :=
  ∑' n : ℕ, (n : ℝ) ^ 2 * d.pmf n

/-- Variance `Var[X] = ∑' n, (n - E[X])² * p(n)`. -/
noncomputable def variance (d : DiscDist) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) - d.expect) ^ 2 * d.pmf n

/-- Finite second moment predicate (`E[X²] < ∞`). -/
def HasFiniteSecondMoment (d : DiscDist) : Prop :=
  Summable (fun n : ℕ => (n : ℝ) ^ 2 * d.pmf n)

/-- Point mass at `k : ℕ`. -/
def dirac (k : ℕ) : DiscDist where
  pmf := fun n => if n = k then 1 else 0
  nonneg := fun n => by split_ifs <;> norm_num
  summable := summable_of_ne_finset_zero (s := {k}) (fun n hn => by
    simp [Finset.mem_singleton.not.mp hn])
  sum_eq_one := by simp

theorem summable_tail (d : DiscDist) (t : ℕ) :
    Summable (fun n : ℕ => if t < n then d.pmf n else 0) :=
  Summable.of_nonneg_of_le
    (fun n => by split_ifs <;> [exact d.nonneg n; exact le_rfl])
    (fun n => by split_ifs <;> [exact le_rfl; exact d.nonneg n])
    d.summable

theorem summable_tailReal (d : DiscDist) (B : ℝ) :
    Summable (fun n : ℕ => if B < (n : ℝ) then d.pmf n else 0) :=
  Summable.of_nonneg_of_le
    (fun n => by split_ifs <;> [exact d.nonneg n; exact le_rfl])
    (fun n => by split_ifs <;> [exact le_rfl; exact d.nonneg n])
    d.summable

theorem tail_nonneg (d : DiscDist) (t : ℕ) : 0 ≤ d.tail t :=
  tsum_nonneg fun n => by split_ifs <;> [exact d.nonneg n; exact le_rfl]

theorem tail_le_one (d : DiscDist) (t : ℕ) : d.tail t ≤ 1 := by
  rw [← d.sum_eq_one]
  exact (d.summable_tail t).tsum_le_tsum
    (fun n => by split_ifs <;> [exact le_rfl; exact d.nonneg n]) d.summable

theorem tail_antitone (d : DiscDist) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) : d.tail t₂ ≤ d.tail t₁ :=
  (d.summable_tail t₂).tsum_le_tsum
    (fun n => by
      split_ifs with h2 h1
      · exact le_rfl
      · omega
      · exact d.nonneg n
      · exact le_rfl)
    (d.summable_tail t₁)

theorem tailReal_le_tail_of_le (d : DiscDist) {B : ℝ} {t : ℕ} (h : (t : ℝ) ≤ B) :
    d.tailReal B ≤ d.tail t :=
  (d.summable_tailReal B).tsum_le_tsum
    (fun n => by
      split_ifs with hB ht
      · exact le_rfl
      · exfalso
        have hnt : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.le_of_not_lt ht
        linarith
      · exact d.nonneg n
      · exact le_rfl)
    (d.summable_tail t)

theorem tail_eq_tailReal (d : DiscDist) (t : ℕ) : d.tail t = d.tailReal (t : ℝ) := by
  unfold tail tailReal
  refine tsum_congr fun n => ?_
  have hiff : t < n ↔ (t : ℝ) < (n : ℝ) := Nat.cast_lt.symm
  simp only [hiff]

theorem summable_expect_of_secondMoment (d : DiscDist) (h2 : d.HasFiniteSecondMoment) :
    Summable (fun n : ℕ => (n : ℝ) * d.pmf n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg n) (d.nonneg n))
    (fun n => ?_) h2
  have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    cases n with
    | zero => simp
    | succ m =>
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
  exact mul_le_mul_of_nonneg_right hle (d.nonneg n)

theorem summable_variance_of_secondMoment (d : DiscDist) (h2 : d.HasFiniteSecondMoment) :
    Summable (fun n : ℕ => ((n : ℝ) - d.expect) ^ 2 * d.pmf n) := by
  have h1 := d.summable_expect_of_secondMoment h2
  have hexp : (fun n : ℕ => ((n : ℝ) - d.expect) ^ 2 * d.pmf n) =
      fun n : ℕ => (n : ℝ) ^ 2 * d.pmf n - 2 * d.expect * ((n : ℝ) * d.pmf n) +
        d.expect ^ 2 * d.pmf n := by
    funext n; ring
  rw [hexp]
  exact (h2.sub (h1.mul_left (2 * d.expect))).add (d.summable.mul_left (d.expect ^ 2))

theorem variance_eq_secondMoment_sub_sq (d : DiscDist) (h2 : d.HasFiniteSecondMoment) :
    d.variance = d.secondMoment - d.expect ^ 2 := by
  have h1 := d.summable_expect_of_secondMoment h2
  have hexp : (fun n : ℕ => ((n : ℝ) - d.expect) ^ 2 * d.pmf n) =
      fun n : ℕ => (n : ℝ) ^ 2 * d.pmf n - 2 * d.expect * ((n : ℝ) * d.pmf n) +
        d.expect ^ 2 * d.pmf n := by
    funext n; ring
  unfold variance secondMoment
  rw [hexp, (h2.sub (h1.mul_left (2 * d.expect))).tsum_add (d.summable.mul_left (d.expect ^ 2)),
    h2.tsum_sub (h1.mul_left (2 * d.expect)), tsum_mul_left, tsum_mul_left, d.sum_eq_one]
  change (∑' n : ℕ, (n : ℝ) ^ 2 * d.pmf n) - 2 * d.expect * d.expect + d.expect ^ 2 * 1 = _
  ring

theorem expect_nonneg (d : DiscDist) : 0 ≤ d.expect :=
  tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg n) (d.nonneg n)

theorem variance_nonneg (d : DiscDist) : 0 ≤ d.variance :=
  tsum_nonneg fun n => mul_nonneg (sq_nonneg _) (d.nonneg n)

/-! ## Section 2: 3-Line Rational Chebyshev Global Cap (`B6`, ZERO `Real.exp`!) -/

/-- **General Rational Chebyshev One-Sided Tail Bound:**
For any `d : DiscDist` with finite second moment, mean `d.expect ≤ E`, variance `d.variance ≤ V`,
and slack `0 < eps` (`0 < E`):
`Pr[X > (1 + eps) * E] ≤ V / (eps * E)²`. -/
theorem chebyshev_disc_cap_general (d : DiscDist) (h2 : d.HasFiniteSecondMoment)
    {E V eps : ℝ} (hE_pos : 0 < E) (heps_pos : 0 < eps)
    (hmean : d.expect ≤ E) (hvar : d.variance ≤ V) :
    d.tailReal ((1 + eps) * E) ≤ V / (eps * E) ^ 2 := by
  have hden_pos : 0 < (eps * E) ^ 2 := sq_pos_of_pos (mul_pos heps_pos hE_pos)
  rw [le_div_iff₀ hden_pos]
  have hsum_v := d.summable_variance_of_secondMoment h2
  have hpt : ∀ n : ℕ,
      (if (1 + eps) * E < (n : ℝ) then d.pmf n else 0) * (eps * E) ^ 2 ≤
        ((n : ℝ) - d.expect) ^ 2 * d.pmf n := by
    intro n
    by_cases hn : (1 + eps) * E < (n : ℝ)
    · simp only [hn, ↓reduceIte]
      have hdiff : eps * E ≤ (n : ℝ) - d.expect := by linarith
      have hsq : (eps * E) ^ 2 ≤ ((n : ℝ) - d.expect) ^ 2 :=
        pow_le_pow_left₀ (mul_pos heps_pos hE_pos).le hdiff 2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hsq (d.nonneg n)
    · simp only [hn, ↓reduceIte, zero_mul]
      exact mul_nonneg (sq_nonneg _) (d.nonneg n)
  calc d.tailReal ((1 + eps) * E) * (eps * E) ^ 2
      = ∑' n : ℕ, (if (1 + eps) * E < (n : ℝ) then d.pmf n else 0) * (eps * E) ^ 2 := by
        unfold tailReal; rw [← tsum_mul_right]
    _ ≤ ∑' n : ℕ, ((n : ℝ) - d.expect) ^ 2 * d.pmf n :=
        ((d.summable_tailReal _).mul_right _).tsum_le_tsum hpt hsum_v
    _ = d.variance := rfl
    _ ≤ V := hvar

/-- **3-Line Rational `1.05`-Cap Chebyshev Bound (`chebyshev_global_cap`):**
`Pr[X > (21/20) * E] ≤ V / ((1/20) * E)²` (ZERO `Real.exp`!). -/
theorem chebyshev_global_cap (d : DiscDist) (h2 : d.HasFiniteSecondMoment)
    {E V : ℝ} (hE_pos : 0 < E) (hmean : d.expect ≤ E) (hvar : d.variance ≤ V) :
    d.tailReal ((21 / 20 : ℝ) * E) ≤ V / ((1 / 20 : ℝ) * E) ^ 2 := by
  have h := chebyshev_disc_cap_general d h2 hE_pos (by norm_num : (0 : ℝ) < 1 / 20) hmean hvar
  norm_num at h ⊢
  exact h

/-- Finite-space (`Finset`) rational Chebyshev `1.05`-cap (zero `tsum`, zero `Real.exp`). -/
theorem chebyshev_finset_cap {ι : Type*} (s : Finset ι) (w X : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) {E V : ℝ} (hE_pos : 0 < E)
    (hmean : ∑ i ∈ s, w i * X i ≤ E)
    (hvar : ∑ i ∈ s, w i * (X i - ∑ j ∈ s, w j * X j) ^ 2 ≤ V) :
    (∑ i ∈ s, if (21 / 20 : ℝ) * E < X i then w i else 0) ≤ V / ((1 / 20 : ℝ) * E) ^ 2 := by
  have hden_pos : 0 < ((1 / 20 : ℝ) * E) ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos, Finset.sum_mul]
  set μ := ∑ j ∈ s, w j * X j
  calc ∑ i ∈ s, (if (21 / 20 : ℝ) * E < X i then w i else 0) * ((1 / 20 : ℝ) * E) ^ 2
      ≤ ∑ i ∈ s, w i * (X i - μ) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hX : (21 / 20 : ℝ) * E < X i
        · simp only [hX, ↓reduceIte]
          have hdiff : (1 / 20 : ℝ) * E ≤ X i - μ := by linarith
          have hsq : ((1 / 20 : ℝ) * E) ^ 2 ≤ (X i - μ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdiff 2
          exact mul_le_mul_of_nonneg_left hsq (hw i hi)
        · simp only [hX, ↓reduceIte, zero_mul]
          exact mul_nonneg (hw i hi) (sq_nonneg _)
    _ ≤ V := hvar

/-! ## Section 3: Stochastic Domination & Layer-Cake Monotone Expectation -/

/-- `p` is stochastically dominated by `q` (`p ≤_st q`): `∀ t, Pr_p[X > t] ≤ Pr_q[X > t]`. -/
def StochDom (p q : DiscDist) : Prop :=
  ∀ t : ℕ, p.tail t ≤ q.tail t

theorem stochDom_refl (p : DiscDist) : StochDom p p := fun _ => le_rfl

theorem stochDom_trans {p q r : DiscDist} (h1 : StochDom p q) (h2 : StochDom q r) :
    StochDom p r := fun t => le_trans (h1 t) (h2 t)

/-- Layer-cake / Abel summation identity for any bounded monotone `f : ℕ → ℝ`:
`∑' n, f n * d.pmf n = f 0 + ∑' t, (f (t + 1) - f t) * d.tail t`. -/
theorem expect_monotone_eq_tail_sum (d : DiscDist) (f : ℕ → ℝ)
    (hmono : ∀ t, f t ≤ f (t + 1)) (hbd : ∃ M : ℝ, ∀ n, f n ≤ M) :
    (∑' n : ℕ, f n * d.pmf n) = f 0 + ∑' t : ℕ, (f (t + 1) - f t) * d.tail t := by
  obtain ⟨M, hM⟩ := hbd
  have hf_ge0 : ∀ n, f 0 ≤ f n := by
    intro n; induction n with
    | zero => exact le_rfl
    | succ k ih => exact le_trans ih (hmono k)
  -- Telescoping: f n - f 0 = ∑ t ∈ range n, (f (t + 1) - f t)
  have htel : ∀ n : ℕ, f n - f 0 = ∑ t ∈ Finset.range n, (f (t + 1) - f t) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
  let g : ℕ × ℕ → ℝ := fun p => if p.2 < p.1 then (f (p.2 + 1) - f p.2) * d.pmf p.1 else 0
  have hg_nn : ∀ p, 0 ≤ g p := fun p => by
    dsimp only [g]
    split_ifs
    · exact mul_nonneg (sub_nonneg.mpr (hmono p.2)) (d.nonneg p.1)
    · exact le_rfl
  have hrow_sum : ∀ n : ℕ, Summable (fun t => g (n, t)) ∧
      (∑' t : ℕ, g (n, t)) = (f n - f 0) * d.pmf n := by
    intro n
    have hfin : Summable (fun t => g (n, t)) :=
      summable_of_ne_finset_zero (s := Finset.range n) fun t ht => by
        have hnot : ¬ (t < n) := by simpa [Finset.mem_range] using ht
        simp [g, hnot]
    refine ⟨hfin, ?_⟩
    rw [tsum_eq_sum (s := Finset.range n) fun t ht => by
      have hnot : ¬ (t < n) := by simpa [Finset.mem_range] using ht
      simp [g, hnot]]
    have hcongr : ∑ t ∈ Finset.range n, g (n, t) =
        ∑ t ∈ Finset.range n, (f (t + 1) - f t) * d.pmf n :=
      Finset.sum_congr rfl fun t ht => by simp [g, Finset.mem_range.mp ht]
    rw [hcongr, ← Finset.sum_mul, ← htel n]
  have hsum_fsub : Summable (fun n : ℕ => (f n - f 0) * d.pmf n) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (sub_nonneg.mpr (hf_ge0 n)) (d.nonneg n))
      (fun n => mul_le_mul_of_nonneg_right (sub_le_sub_right (hM n) (f 0)) (d.nonneg n))
      (d.summable.mul_left (M - f 0))
  have hg_sum : Summable g := by
    rw [summable_prod_of_nonneg hg_nn]
    refine ⟨fun n => (hrow_sum n).1, ?_⟩
    exact hsum_fsub.congr fun n => ((hrow_sum n).2).symm
  have hswap := Summable.tsum_comm (f := fun n t => g (n, t)) hg_sum
  have hlhs_eq : (∑' n : ℕ, f n * d.pmf n) - f 0 = ∑' n : ℕ, (f n - f 0) * d.pmf n := by
    have hsum_f : Summable (fun n : ℕ => f n * d.pmf n) := by
      have hrew : (fun n : ℕ => f n * d.pmf n) = fun n => (f n - f 0) * d.pmf n + f 0 * d.pmf n := by
        funext n; ring
      rw [hrew]
      exact hsum_fsub.add (d.summable.mul_left (f 0))
    have hrew : (fun n : ℕ => (f n - f 0) * d.pmf n) = fun n => f n * d.pmf n - f 0 * d.pmf n := by
      funext n; ring
    rw [hrew, hsum_f.tsum_sub (d.summable.mul_left (f 0)), tsum_mul_left, d.sum_eq_one, mul_one]
  have hcol_eq : ∀ t : ℕ, (∑' n : ℕ, g (n, t)) = (f (t + 1) - f t) * d.tail t := by
    intro t
    unfold tail
    rw [← tsum_mul_left]
    congr 1; funext n
    dsimp only [g]
    split_ifs <;> ring
  have hcomb : (∑' n : ℕ, f n * d.pmf n) - f 0 = ∑' t : ℕ, (f (t + 1) - f t) * d.tail t := by
    rw [hlhs_eq]
    calc ∑' n : ℕ, (f n - f 0) * d.pmf n
        = ∑' n : ℕ, ∑' t : ℕ, g (n, t) := by congr 1; funext n; exact (hrow_sum n).2.symm
      _ = ∑' t : ℕ, ∑' n : ℕ, g (n, t) := hswap.symm
      _ = ∑' t : ℕ, (f (t + 1) - f t) * d.tail t := by congr 1; funext t; exact hcol_eq t
  linarith

/-- **Stochastic Domination Preserves Bounded Monotone Expectations:**
If `p ≤_st q` and `f : ℕ → ℝ` is monotone and bounded above, then `E_p[f] ≤ E_q[f]`. -/
theorem expect_mono_of_stochDom {p q : DiscDist} (hdom : StochDom p q)
    (f : ℕ → ℝ) (hmono : ∀ t, f t ≤ f (t + 1)) (hbd : ∃ M : ℝ, ∀ n, f n ≤ M) :
    (∑' n : ℕ, f n * p.pmf n) ≤ ∑' n : ℕ, f n * q.pmf n := by
  rw [p.expect_monotone_eq_tail_sum f hmono hbd, q.expect_monotone_eq_tail_sum f hmono hbd]
  obtain ⟨M, hM⟩ := hbd
  -- Summability of (f (t + 1) - f t) * tail t via telescoping bound ≤ (M - f 0) * 1
  have hsum_tail_term : ∀ d : DiscDist, Summable (fun t : ℕ => (f (t + 1) - f t) * d.tail t) := by
    intro d
    refine summable_of_sum_le (fun t => mul_nonneg (sub_nonneg.mpr (hmono t)) (d.tail_nonneg t))
      (c := M - f 0) fun s => ?_
    obtain ⟨N, hN⟩ : ∃ N, ∀ t ∈ s, t < N := by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, by simp⟩
      · exact ⟨s.max' hne + 1, fun t ht => Nat.lt_succ_of_le (Finset.le_max' s t ht)⟩
    have hsub : s ⊆ Finset.range N := fun t ht => Finset.mem_range.mpr (hN t ht)
    have htel : ∑ t ∈ Finset.range N, (f (t + 1) - f t) = f N - f 0 := by
      clear hN hsub
      induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ t ∈ s, (f (t + 1) - f t) * d.tail t
        ≤ ∑ t ∈ s, (f (t + 1) - f t) :=
          Finset.sum_le_sum fun t _ =>
            mul_le_of_le_one_right (sub_nonneg.mpr (hmono t)) (d.tail_le_one t)
      _ ≤ ∑ t ∈ Finset.range N, (f (t + 1) - f t) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => sub_nonneg.mpr (hmono t)
      _ = f N - f 0 := htel
      _ ≤ M - f 0 := sub_le_sub_right (hM N) (f 0)
  have hle := (hsum_tail_term p).tsum_le_tsum
    (fun t => mul_le_mul_of_nonneg_left (hdom t) (sub_nonneg.mpr (hmono t)))
    (hsum_tail_term q)
  linarith

/-! ## Section 4: Independent Convolution & Exact i.i.d. Sum Moments -/

/-- Exact discrete convolution `p * q` (distribution of `X + Y` for independent `X ~ p, Y ~ q`). -/
noncomputable def conv (p q : DiscDist) : DiscDist where
  pmf := fun k => ∑ i ∈ Finset.range (k + 1), p.pmf i * q.pmf (k - i)
  nonneg := fun k => Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (q.nonneg (k - i))
  summable := by
    exact summable_sum_mul_range_of_summable_norm'
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (p.nonneg _)] using p.summable) p.summable
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (q.nonneg _)] using q.summable) q.summable
  sum_eq_one := by
    have h1 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (f := p.pmf) (g := q.pmf)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (p.nonneg _)] using p.summable)
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (q.nonneg _)] using q.summable)
    rw [p.sum_eq_one, q.sum_eq_one, mul_one] at h1
    rw [h1]
    refine tsum_congr fun k => ?_
    exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.pmf i * q.pmf j) k).symm

/-- Exact sum-of-independent expectation for any bounded / nonnegative summable function `f : ℕ → ℝ`. -/
theorem tsum_conv_eq_double {p q : DiscDist} (f : ℕ → ℝ)
    (_hf : ∀ n, 0 ≤ f n)
    (hsum : Summable (fun a : ℕ × ℕ => f (a.1 + a.2) * (p.pmf a.1 * q.pmf a.2))) :
    (∑' k : ℕ, f k * (conv p q).pmf k) =
      ∑' i : ℕ, ∑' j : ℕ, f (i + j) * (p.pmf i * q.pmf j) := by
  have hsum_prod : (∑' a : ℕ × ℕ, f (a.1 + a.2) * (p.pmf a.1 * q.pmf a.2)) =
      ∑' i : ℕ, ∑' j : ℕ, f (i + j) * (p.pmf i * q.pmf j) := hsum.tsum_prod
  rw [← hsum_prod]
  let fiberEquiv := Equiv.sigmaFiberEquiv (fun a : ℕ × ℕ => a.1 + a.2)
  rw [← fiberEquiv.tsum_eq (fun a : ℕ × ℕ => f (a.1 + a.2) * (p.pmf a.1 * q.pmf a.2))]
  have hsum_sig := fiberEquiv.summable_iff.mpr hsum
  have hsigma_eq : (∑' c : (y : ℕ) × {x : ℕ × ℕ // x.1 + x.2 = y},
      f ((fiberEquiv c).1 + (fiberEquiv c).2) * (p.pmf (fiberEquiv c).1 * q.pmf (fiberEquiv c).2)) =
      ∑' k : ℕ, ∑' y : {a : ℕ × ℕ // a.1 + a.2 = k},
        f (y.1.1 + y.1.2) * (p.pmf y.1.1 * q.pmf y.1.2) :=
    hsum_sig.tsum_sigma' (fun b => hsum_sig.sigma_factor b)
  rw [hsigma_eq]
  refine tsum_congr fun k => ?_
  have hfib_eq : (∑' y : {a : ℕ × ℕ // a.1 + a.2 = k},
      f (y.1.1 + y.1.2) * (p.pmf y.1.1 * q.pmf y.1.2)) =
      ∑ a ∈ Finset.antidiagonal k, f (a.1 + a.2) * (p.pmf a.1 * q.pmf a.2) := by
    let e : {a : ℕ × ℕ // a.1 + a.2 = k} ≃ {a // a ∈ Finset.antidiagonal k} :=
      Equiv.subtypeEquivRight fun a => Finset.mem_antidiagonal.symm
    rw [← e.symm.tsum_eq, tsum_fintype]
    change ∑ b : {a // a ∈ Finset.antidiagonal k},
      f (b.1.1 + b.1.2) * (p.pmf b.1.1 * q.pmf b.1.2) = _
    exact Finset.sum_attach (Finset.antidiagonal k) (fun a => f (a.1 + a.2) * (p.pmf a.1 * q.pmf a.2))
  rw [hfib_eq]
  have hanti : ∑ a ∈ Finset.antidiagonal k, f (a.1 + a.2) * (p.pmf a.1 * q.pmf a.2) =
      f k * ∑ i ∈ Finset.range (k + 1), p.pmf i * q.pmf (k - i) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f (i + j) * (p.pmf i * q.pmf j)) k,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_cancel' hik]
  exact hanti.symm

theorem conv_hasFiniteSecondMoment {p q : DiscDist}
    (hp : p.HasFiniteSecondMoment) (hq : q.HasFiniteSecondMoment) :
    (conv p q).HasFiniteSecondMoment := by
  have hp1 := p.summable_expect_of_secondMoment hp
  have hq1 := q.summable_expect_of_secondMoment hq
  have hprod_sum : Summable (fun a : ℕ × ℕ => ((a.1 + a.2 : ℕ) : ℝ) ^ 2 * (p.pmf a.1 * q.pmf a.2)) := by
    have hrew : (fun a : ℕ × ℕ => ((a.1 + a.2 : ℕ) : ℝ) ^ 2 * (p.pmf a.1 * q.pmf a.2)) =
        fun a => ((a.1 : ℝ) ^ 2 * p.pmf a.1) * q.pmf a.2 +
          2 * (((a.1 : ℝ) * p.pmf a.1) * ((a.2 : ℝ) * q.pmf a.2)) +
          p.pmf a.1 * ((a.2 : ℝ) ^ 2 * q.pmf a.2) := by
      funext a; push_cast; ring
    rw [hrew]
    refine ((hp.mul_of_nonneg q.summable (fun _ => mul_nonneg (sq_nonneg _) (p.nonneg _)) q.nonneg).add
      ((hp1.mul_of_nonneg hq1 (fun _ => mul_nonneg (Nat.cast_nonneg _) (p.nonneg _))
        (fun _ => mul_nonneg (Nat.cast_nonneg _) (q.nonneg _))).mul_left 2)).add
      (p.summable.mul_of_nonneg hq p.nonneg (fun _ => mul_nonneg (sq_nonneg _) (q.nonneg _)))
  let fiberEquiv := Equiv.sigmaFiberEquiv (fun a : ℕ × ℕ => a.1 + a.2)
  have hsig := fiberEquiv.summable_iff.mpr hprod_sum
  have hbase : Summable (fun k : ℕ => ∑' y : {a : ℕ × ℕ // a.1 + a.2 = k},
      ((y.1.1 + y.1.2 : ℕ) : ℝ) ^ 2 * (p.pmf y.1.1 * q.pmf y.1.2)) :=
    ((summable_sigma_of_nonneg (fun c => mul_nonneg (sq_nonneg _)
      (mul_nonneg (p.nonneg _) (q.nonneg _)))).mp hsig).2
  refine hbase.congr fun k => ?_
  let e : {a : ℕ × ℕ // a.1 + a.2 = k} ≃ {a // a ∈ Finset.antidiagonal k} :=
    Equiv.subtypeEquivRight fun a => Finset.mem_antidiagonal.symm
  rw [← e.symm.tsum_eq, tsum_fintype]
  have hattach : (∑ b : {a // a ∈ Finset.antidiagonal k},
      ((b.1.1 + b.1.2 : ℕ) : ℝ) ^ 2 * (p.pmf b.1.1 * q.pmf b.1.2)) =
      ∑ a ∈ Finset.antidiagonal k, ((a.1 + a.2 : ℕ) : ℝ) ^ 2 * (p.pmf a.1 * q.pmf a.2) :=
    Finset.sum_attach (Finset.antidiagonal k)
      (fun a => ((a.1 + a.2 : ℕ) : ℝ) ^ 2 * (p.pmf a.1 * q.pmf a.2))
  change (∑ b : {a // a ∈ Finset.antidiagonal k},
      ((b.1.1 + b.1.2 : ℕ) : ℝ) ^ 2 * (p.pmf b.1.1 * q.pmf b.1.2)) =
      (k : ℝ) ^ 2 * ∑ i ∈ Finset.range (k + 1), p.pmf i * q.pmf (k - i)
  rw [hattach, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((i + j : ℕ) : ℝ) ^ 2 * (p.pmf i * q.pmf j)) k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel' hik]

theorem expect_conv {p q : DiscDist}
    (hp : p.HasFiniteSecondMoment) (hq : q.HasFiniteSecondMoment) :
    (conv p q).expect = p.expect + q.expect := by
  have hp1 := p.summable_expect_of_secondMoment hp
  have hq1 := q.summable_expect_of_secondMoment hq
  have hsum : Summable (fun a : ℕ × ℕ => ((a.1 + a.2 : ℕ) : ℝ) * (p.pmf a.1 * q.pmf a.2)) := by
    have hrew : (fun a : ℕ × ℕ => ((a.1 + a.2 : ℕ) : ℝ) * (p.pmf a.1 * q.pmf a.2)) =
        fun a => ((a.1 : ℝ) * p.pmf a.1) * q.pmf a.2 + p.pmf a.1 * ((a.2 : ℝ) * q.pmf a.2) := by
      funext a; push_cast; ring
    rw [hrew]
    exact (hp1.mul_of_nonneg q.summable (fun _ => mul_nonneg (Nat.cast_nonneg _) (p.nonneg _)) q.nonneg).add
      (p.summable.mul_of_nonneg hq1 p.nonneg (fun _ => mul_nonneg (Nat.cast_nonneg _) (q.nonneg _)))
  unfold expect
  rw [tsum_conv_eq_double (fun n => (n : ℝ)) (fun n => Nat.cast_nonneg n) hsum]
  have hinner : ∀ i : ℕ, (∑' j : ℕ, ((i + j : ℕ) : ℝ) * (p.pmf i * q.pmf j)) =
      (i : ℝ) * p.pmf i + p.pmf i * q.expect := by
    intro i
    have hrew : (fun j : ℕ => ((i + j : ℕ) : ℝ) * (p.pmf i * q.pmf j)) =
        fun j => ((i : ℝ) * p.pmf i) * q.pmf j + p.pmf i * ((j : ℝ) * q.pmf j) := by
      funext j; push_cast; ring
    rw [hrew, (q.summable.mul_left _).tsum_add (hq1.mul_left _), tsum_mul_left, tsum_mul_left,
      q.sum_eq_one, mul_one]; rfl
  simp_rw [hinner]
  rw [hp1.tsum_add (p.summable.mul_right q.expect), tsum_mul_right, p.sum_eq_one, one_mul]; rfl

theorem variance_conv {p q : DiscDist}
    (hp : p.HasFiniteSecondMoment) (hq : q.HasFiniteSecondMoment) :
    (conv p q).variance = p.variance + q.variance := by
  have hp1 := p.summable_expect_of_secondMoment hp
  have hq1 := q.summable_expect_of_secondMoment hq
  have hc2 := conv_hasFiniteSecondMoment hp hq
  rw [variance_eq_secondMoment_sub_sq _ hc2, variance_eq_secondMoment_sub_sq _ hp,
    variance_eq_secondMoment_sub_sq _ hq, expect_conv hp hq]
  have hprod_sum : Summable (fun a : ℕ × ℕ => ((a.1 + a.2 : ℕ) : ℝ) ^ 2 * (p.pmf a.1 * q.pmf a.2)) := by
    have hrew : (fun a : ℕ × ℕ => ((a.1 + a.2 : ℕ) : ℝ) ^ 2 * (p.pmf a.1 * q.pmf a.2)) =
        fun a => ((a.1 : ℝ) ^ 2 * p.pmf a.1) * q.pmf a.2 +
          2 * (((a.1 : ℝ) * p.pmf a.1) * ((a.2 : ℝ) * q.pmf a.2)) +
          p.pmf a.1 * ((a.2 : ℝ) ^ 2 * q.pmf a.2) := by
      funext a; push_cast; ring
    rw [hrew]
    refine ((hp.mul_of_nonneg q.summable (fun _ => mul_nonneg (sq_nonneg _) (p.nonneg _)) q.nonneg).add
      ((hp1.mul_of_nonneg hq1 (fun _ => mul_nonneg (Nat.cast_nonneg _) (p.nonneg _))
        (fun _ => mul_nonneg (Nat.cast_nonneg _) (q.nonneg _))).mul_left 2)).add
      (p.summable.mul_of_nonneg hq p.nonneg (fun _ => mul_nonneg (sq_nonneg _) (q.nonneg _)))
  have hsec : (conv p q).secondMoment = p.secondMoment + 2 * p.expect * q.expect + q.secondMoment := by
    unfold secondMoment
    rw [tsum_conv_eq_double (fun n => (n : ℝ) ^ 2) (fun n => sq_nonneg _) hprod_sum]
    have hinner : ∀ i : ℕ, (∑' j : ℕ, ((i + j : ℕ) : ℝ) ^ 2 * (p.pmf i * q.pmf j)) =
        (i : ℝ) ^ 2 * p.pmf i + 2 * ((i : ℝ) * p.pmf i) * q.expect + p.pmf i * q.secondMoment := by
      intro i
      have hrew : (fun j : ℕ => ((i + j : ℕ) : ℝ) ^ 2 * (p.pmf i * q.pmf j)) =
          fun j => ((i : ℝ) ^ 2 * p.pmf i) * q.pmf j +
            (2 * ((i : ℝ) * p.pmf i)) * ((j : ℝ) * q.pmf j) +
            p.pmf i * ((j : ℝ) ^ 2 * q.pmf j) := by
        funext j; push_cast; ring
      rw [hrew, ((q.summable.mul_left _).add (hq1.mul_left _)).tsum_add (hq.mul_left _),
        (q.summable.mul_left _).tsum_add (hq1.mul_left _),
        tsum_mul_left, tsum_mul_left, tsum_mul_left, q.sum_eq_one, mul_one]; rfl
    simp_rw [hinner]
    rw [(hp.add ((hp1.mul_left 2).mul_right q.expect)).tsum_add (p.summable.mul_right q.secondMoment),
      hp.tsum_add ((hp1.mul_left 2).mul_right q.expect),
      tsum_mul_right, tsum_mul_left, tsum_mul_right, p.sum_eq_one, one_mul]; rfl
  rw [hsec]; ring

/-- Tail of a convolution: `Pr[X + Y > B] = ∑' i, p(i) * Pr[i + Y > B]`. -/
theorem tail_conv_eq (p q : DiscDist) (B : ℕ) :
    (conv p q).tail B =
      ∑' i : ℕ, (if B < i then (1 : ℝ) else q.tail (B - i)) * p.pmf i := by
  have hsum : Summable (fun a : ℕ × ℕ =>
      (if B < a.1 + a.2 then (1 : ℝ) else 0) * (p.pmf a.1 * q.pmf a.2)) := by
    refine Summable.of_nonneg_of_le
      (fun a => mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (p.nonneg a.1) (q.nonneg a.2)))
      (fun a => mul_le_of_le_one_left (mul_nonneg (p.nonneg a.1) (q.nonneg a.2))
        (by split_ifs <;> norm_num))
      (p.summable.mul_of_nonneg q.summable p.nonneg q.nonneg)
  have hlhs : (conv p q).tail B = ∑' k : ℕ, (if B < k then (1 : ℝ) else 0) * (conv p q).pmf k := by
    unfold tail; congr 1; funext k; split_ifs <;> simp
  rw [hlhs, tsum_conv_eq_double (fun k => if B < k then (1 : ℝ) else 0)
    (fun k => by split_ifs <;> norm_num) hsum]
  congr 1; funext i
  by_cases hi : B < i
  · simp only [hi, ↓reduceIte, one_mul]
    have hall : ∀ j : ℕ, (if B < i + j then (1 : ℝ) else 0) * (p.pmf i * q.pmf j) =
        p.pmf i * q.pmf j := fun j => by
      have : B < i + j := by omega
      simp [this]
    simp_rw [hall]
    rw [tsum_mul_left, q.sum_eq_one, mul_one]
  · simp only [hi, ↓reduceIte]
    unfold tail
    rw [mul_comm, ← tsum_mul_left]
    congr 1; funext j
    have hiff : B < i + j ↔ B - i < j := by omega
    simp only [hiff]
    split_ifs <;> ring

/-- `N`-fold i.i.d. sum of `ν`. -/
noncomputable def iidSum : ℕ → DiscDist → DiscDist
  | 0, _ => dirac 0
  | n + 1, ν => conv ν (iidSum n ν)

theorem dirac_zero_hasFiniteSecondMoment : (dirac 0).HasFiniteSecondMoment :=
  summable_of_ne_finset_zero (s := {0}) fun n hn => by
    simp [dirac, Finset.mem_singleton.not.mp hn]

theorem dirac_zero_expect : (dirac 0).expect = 0 := by
  unfold expect dirac; simp

theorem dirac_zero_variance : (dirac 0).variance = 0 := by
  unfold variance
  rw [dirac_zero_expect]
  simp [dirac]

theorem iidSum_hasFiniteSecondMoment (N : ℕ) {ν : DiscDist} (hν : ν.HasFiniteSecondMoment) :
    (iidSum N ν).HasFiniteSecondMoment := by
  induction N with
  | zero => exact dirac_zero_hasFiniteSecondMoment
  | succ n ih => exact conv_hasFiniteSecondMoment hν ih

theorem expect_iidSum (N : ℕ) {ν : DiscDist} (hν : ν.HasFiniteSecondMoment) :
    (iidSum N ν).expect = (N : ℝ) * ν.expect := by
  induction N with
  | zero => simp [iidSum, dirac_zero_expect]
  | succ n ih =>
    rw [iidSum, expect_conv hν (iidSum_hasFiniteSecondMoment n hν), ih, Nat.cast_succ]
    ring

theorem variance_iidSum (N : ℕ) {ν : DiscDist} (hν : ν.HasFiniteSecondMoment) :
    (iidSum N ν).variance = (N : ℝ) * ν.variance := by
  induction N with
  | zero => simp [iidSum, dirac_zero_variance]
  | succ n ih =>
    rw [iidSum, variance_conv hν (iidSum_hasFiniteSecondMoment n hν), ih, Nat.cast_succ]
    ring

/-! ## Section 5: Adapted (Non-Independent) Sum Stochastic Domination (`B6`) -/

/-- One-step adapted kernel composition: given a state/outcome distribution `w : α → ℝ`
(`w ω ≥ 0`, `∑' ω, w ω = 1`), current step tick count `ticks : α → ℕ`, and history-dependent
remaining tick distribution `rest : α → DiscDist`, the total tick distribution has PMF
`m ↦ ∑' ω, w ω * (if ticks ω ≤ m then (rest ω).pmf (m - ticks ω) else 0)`. -/
theorem adapted_step_stochDom {α : Type*} (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a)
    (hw_sum : Summable w) (hw_one : (∑' a, w a) = 1)
    (ticks : α → ℕ) (rest : α → DiscDist) (ν targetRest : DiscDist)
    (hstep_dom : ∀ t : ℕ, (∑' a, if t < ticks a then w a else 0) ≤ ν.tail t)
    (hrest_dom : ∀ a, StochDom (rest a) targetRest)
    (total : DiscDist)
    (htotal_tail : ∀ B : ℕ,
      total.tail B =
        ∑' a, w a * (if B < ticks a then (1 : ℝ) else (rest a).tail (B - ticks a))) :
    StochDom total (conv ν targetRest) := by
  intro B
  rw [htotal_tail B, tail_conv_eq ν targetRest B]
  -- Define monotone bounded function f(t) = Pr[t + Y > B] for Y ~ targetRest!
  let f : ℕ → ℝ := fun t => if B < t then (1 : ℝ) else targetRest.tail (B - t)
  have hf_mono : ∀ t : ℕ, f t ≤ f (t + 1) := by
    intro t
    dsimp only [f]
    by_cases ht : B < t
    · have ht1 : B < t + 1 := by omega
      simp [ht, ht1]
    · by_cases ht1 : B < t + 1
      · simp only [ht, ht1, ↓reduceIte]
        exact targetRest.tail_le_one (B - t)
      · simp only [ht, ht1, ↓reduceIte]
        exact targetRest.tail_antitone (by omega)
  have hf_bd : ∃ M : ℝ, ∀ t, f t ≤ M := ⟨1, fun t => by
    dsimp only [f]; split_ifs
    · exact le_rfl
    · exact targetRest.tail_le_one _⟩
  have hf_nn : ∀ t, 0 ≤ f t := fun t => by
    dsimp only [f]; split_ifs
    · exact zero_le_one
    · exact targetRest.tail_nonneg _
  have hf_le1 : ∀ t, f t ≤ 1 := fun t => by
    dsimp only [f]; split_ifs
    · exact le_rfl
    · exact targetRest.tail_le_one _
  -- Step 1: Bound history-dependent `rest a` uniformly by `targetRest`!
  have hsum_lhs : Summable (fun a => w a * (if B < ticks a then (1 : ℝ) else (rest a).tail (B - ticks a))) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (hw_nn a) (by split_ifs <;> [exact zero_le_one; exact (rest a).tail_nonneg _]))
      (fun a => mul_le_of_le_one_right (hw_nn a) (by split_ifs <;> [exact le_rfl; exact (rest a).tail_le_one _]))
      hw_sum
  have hsum_mid : Summable (fun a => w a * f (ticks a)) :=
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (hw_nn a) (hf_nn _))
      (fun a => mul_le_of_le_one_right (hw_nn a) (hf_le1 _))
      hw_sum
  have hstep1 : (∑' a, w a * (if B < ticks a then (1 : ℝ) else (rest a).tail (B - ticks a))) ≤
      ∑' a, w a * f (ticks a) := by
    refine hsum_lhs.tsum_le_tsum (fun a => ?_) hsum_mid
    apply mul_le_mul_of_nonneg_left _ (hw_nn a)
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · exact hrest_dom a (B - ticks a)
  -- Step 2: Push forward `(w, ticks)` to a `DiscDist` `p_step` on `ℕ`!
  let fiberEquiv := Equiv.sigmaFiberEquiv ticks
  have hsum_sig := fiberEquiv.summable_iff.mpr hw_sum
  let p_step : DiscDist := {
    pmf := fun t => ∑' x : {a : α // ticks a = t}, w x.1
    nonneg := fun t => tsum_nonneg fun x => hw_nn x.1
    summable := ((summable_sigma_of_nonneg (fun c => hw_nn (fiberEquiv c))).mp hsum_sig).2
    sum_eq_one := by
      have hts := hsum_sig.tsum_sigma' (fun b => hsum_sig.sigma_factor b)
      change (∑' b : ℕ, ∑' x : {a : α // ticks a = b}, (w ∘ fiberEquiv) ⟨b, x⟩) = 1
      rw [← hts]
      change (∑' p, w (fiberEquiv p)) = 1
      rw [fiberEquiv.tsum_eq w, hw_one]
  }
  have hp_dom : StochDom p_step ν := by
    intro t
    have htail_eq : p_step.tail t = ∑' a, if t < ticks a then w a else 0 := by
      let w_cut : α → ℝ := fun a => if t < ticks a then w a else 0
      have hw_cut : Summable w_cut :=
        Summable.of_nonneg_of_le
          (fun a => by dsimp only [w_cut]; split_ifs <;> [exact hw_nn a; exact le_rfl])
          (fun a => by dsimp only [w_cut]; split_ifs <;> [exact le_rfl; exact hw_nn a])
          hw_sum
      have hsig_cut := fiberEquiv.summable_iff.mpr hw_cut
      have hts_cut : (∑' a, w_cut a) =
          ∑' k : ℕ, ∑' x : {a : α // ticks a = k}, w_cut x.1 := by
        rw [← fiberEquiv.tsum_eq w_cut]
        exact hsig_cut.tsum_sigma' (fun b => hsig_cut.sigma_factor b)
      rw [show (∑' a, if t < ticks a then w a else 0) = ∑' a, w_cut a from rfl, hts_cut]
      unfold tail
      refine tsum_congr fun k => ?_
      by_cases hk : t < k
      · simp only [hk, ↓reduceIte, p_step]
        refine tsum_congr fun x => ?_
        have htx : t < ticks x.1 := by rw [x.2]; exact hk
        simp [w_cut, htx]
      · simp only [hk, ↓reduceIte]
        symm
        convert tsum_zero with x
        have htx : ¬ (t < ticks x.1) := by rw [x.2]; exact hk
        simp [w_cut, htx]
    rw [htail_eq]
    exact hstep_dom t
  have hmid_eq : (∑' a, w a * f (ticks a)) = ∑' t : ℕ, f t * p_step.pmf t := by
    have hsig_f := fiberEquiv.summable_iff.mpr hsum_mid
    have hts_f : (∑' a, w a * f (ticks a)) =
        ∑' t : ℕ, ∑' x : {a : α // ticks a = t}, w x.1 * f (ticks x.1) := by
      rw [← fiberEquiv.tsum_eq (fun a => w a * f (ticks a))]
      exact hsig_f.tsum_sigma' (fun b => hsig_f.sigma_factor b)
    rw [hts_f]
    refine tsum_congr fun t => ?_
    have hrew : (fun x : {a : α // ticks a = t} => w x.1 * f (ticks x.1)) =
        fun x => f t * w x.1 := by
      funext x; rw [x.2, mul_comm]
    rw [hrew, tsum_mul_left]
  calc (∑' a, w a * (if B < ticks a then (1 : ℝ) else (rest a).tail (B - ticks a)))
      ≤ ∑' a, w a * f (ticks a) := hstep1
    _ = ∑' t : ℕ, f t * p_step.pmf t := hmid_eq
    _ ≤ ∑' t : ℕ, f t * ν.pmf t := expect_mono_of_stochDom hp_dom f hf_mono hf_bd

/-- Inductive witness that a total tick distribution `d` comes from `N` adapted (possibly
history-dependent!) steps, each conditionally stochastically dominated by `ν`. -/
inductive AdaptedDom (ν : DiscDist) : ℕ → DiscDist → Prop
  | zero : AdaptedDom ν 0 (dirac 0)
  | step {N : ℕ} {α : Type*} (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a)
      (hw_sum : Summable w) (hw_one : (∑' a, w a) = 1)
      (ticks : α → ℕ) (rest : α → DiscDist) (total : DiscDist)
      (hstep_dom : ∀ t : ℕ, (∑' a, if t < ticks a then w a else 0) ≤ ν.tail t)
      (hrest : ∀ a, AdaptedDom ν N (rest a))
      (htotal_tail : ∀ B : ℕ,
        total.tail B =
          ∑' a, w a * (if B < ticks a then (1 : ℝ) else (rest a).tail (B - ticks a))) :
      AdaptedDom ν (N + 1) total

/-- Any `N`-step adapted process with per-step conditional domination by `ν` is stochastically
dominated by the `N`-fold i.i.d. sum `iidSum N ν`. -/
theorem adaptedDom_stochDom {ν : DiscDist} {N : ℕ} {total : DiscDist}
    (h : AdaptedDom ν N total) : StochDom total (iidSum N ν) := by
  induction h with
  | zero => exact stochDom_refl (dirac 0)
  | step w hw_nn hw_sum hw_one ticks rest total hstep_dom _ htotal_tail ih =>
    exact adapted_step_stochDom w hw_nn hw_sum hw_one ticks rest ν (iidSum _ ν)
      hstep_dom ih total htotal_tail

/-- **Master `B6` Adapted Global Chebyshev Cap (`chebyshev_adapted_global_cap`):**
For ANY `N ≥ 1` adapted (history-dependent) coordinate tick steps each conditionally dominated
by `ν` (with `ν.expect ≤ E₁`, `0 < E₁`, `ν.variance ≤ V₁`):
```
  Pr[∑_{i=0}^{N-1} T_i > (21 / 20) * (N * E₁)]
    ≤ (N * V₁) / ((1 / 20) * (N * E₁))² = 400 * V₁ / (N * E₁²).
```
Note: ZERO `Real.exp`! Works directly with `Klein1D`'s dominating tick distribution
(`E₁ = 2948/100`, `V₁ = 5553/10`). -/
theorem chebyshev_adapted_global_cap {ν : DiscDist} (hν2 : ν.HasFiniteSecondMoment)
    {N : ℕ} (hN : 1 ≤ N) {total : DiscDist} (hadapt : AdaptedDom ν N total)
    {E₁ V₁ : ℝ} (hE₁ : 0 < E₁) (hmean : ν.expect ≤ E₁) (hvar : ν.variance ≤ V₁) :
    total.tailReal ((21 / 20 : ℝ) * ((N : ℝ) * E₁)) ≤
      ((N : ℝ) * V₁) / ((1 / 20 : ℝ) * ((N : ℝ) * E₁)) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hE_tot_pos : 0 < (N : ℝ) * E₁ := mul_pos hN_pos hE₁
  have hdom : StochDom total (iidSum N ν) := adaptedDom_stochDom hadapt
  -- Lift integer tail domination to real threshold `B = (21/20) * (N * E₁) ≥ 0` via `⌊B⌋₊`!
  set B : ℝ := (21 / 20 : ℝ) * ((N : ℝ) * E₁)
  have hB_nn : 0 ≤ B := by positivity
  have htail_real_le : total.tailReal B ≤ (iidSum N ν).tailReal B := by
    have hiff : ∀ n : ℕ, B < (n : ℝ) ↔ Nat.floor B < n := fun n =>
      (Nat.floor_lt hB_nn).symm
    have hrew1 : total.tailReal B = total.tail (Nat.floor B) := by
      unfold tailReal tail; congr 1; funext n; simp [hiff n]
    have hrew2 : (iidSum N ν).tailReal B = (iidSum N ν).tail (Nat.floor B) := by
      unfold tailReal tail; congr 1; funext n; simp [hiff n]
    rw [hrew1, hrew2]
    exact hdom (Nat.floor B)
  have hiid_2 := iidSum_hasFiniteSecondMoment N hν2
  have hiid_mean : (iidSum N ν).expect ≤ (N : ℝ) * E₁ := by
    rw [expect_iidSum N hν2]
    exact mul_le_mul_of_nonneg_left hmean hN_pos.le
  have hiid_var : (iidSum N ν).variance ≤ (N : ℝ) * V₁ := by
    rw [variance_iidSum N hν2]
    exact mul_le_mul_of_nonneg_left hvar hN_pos.le
  exact le_trans htail_real_le
    (chebyshev_global_cap (iidSum N ν) hiid_2 hE_tot_pos hiid_mean hiid_var)

/-- Simplified rational form `((N * V₁) / ((1/20) * (N * E₁))²) = 400 * V₁ / (N * E₁²)`. -/
theorem chebyshev_cap_formula {N : ℕ} (hN : 1 ≤ N) {E₁ V₁ : ℝ} (hE₁ : 0 < E₁) :
    ((N : ℝ) * V₁) / ((1 / 20 : ℝ) * ((N : ℝ) * E₁)) ^ 2 =
      400 * V₁ / ((N : ℝ) * E₁ ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  field_simp [hN_pos.ne', hE₁.ne']
  ring

end DiscDist

/-- Top-level export of the 3-line rational `1.05`-cap Chebyshev bound (`chebyshev_global_cap`). -/
theorem chebyshev_global_cap (d : DiscDist) (h2 : d.HasFiniteSecondMoment)
    {E V : ℝ} (hE_pos : 0 < E) (hmean : d.expect ≤ E) (hvar : d.variance ≤ V) :
    d.tailReal ((21 / 20 : ℝ) * E) ≤ V / ((1 / 20 : ℝ) * E) ^ 2 :=
  DiscDist.chebyshev_global_cap d h2 hE_pos hmean hvar

/-- Top-level export of the adapted `N`-step stochastic-domination global Chebyshev cap. -/
theorem chebyshev_adapted_global_cap {ν : DiscDist} (hν2 : ν.HasFiniteSecondMoment)
    {N : ℕ} (hN : 1 ≤ N) {total : DiscDist} (hadapt : DiscDist.AdaptedDom ν N total)
    {E₁ V₁ : ℝ} (hE₁ : 0 < E₁) (hmean : ν.expect ≤ E₁) (hvar : ν.variance ≤ V₁) :
    total.tailReal ((21 / 20 : ℝ) * ((N : ℝ) * E₁)) ≤
      ((N : ℝ) * V₁) / ((1 / 20 : ℝ) * ((N : ℝ) * E₁)) ^ 2 :=
  DiscDist.chebyshev_adapted_global_cap hν2 hN hadapt hE₁ hmean hvar

end Submission.Math.ChebyshevCap
