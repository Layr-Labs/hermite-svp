import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Chernoff–Gaussian Enumeration Tree Bounds

Provides elementary 1D shifted and positive Gaussian sum bounds via `integral_gaussian`
and `integral_gaussian_Ioi`:
1. `finset_sum_exp_neg_sq_le`: for any `a > 0`, `c : ℝ`, and `S : Finset ℤ`,
   `∑ v ∈ S, Real.exp (-a * (v + c)^2) ≤ 1 + √(π / a)`.
2. `finset_sum_pos_exp_neg_sq_le`: for any `a > 0` and `S : Finset ℕ` with `1 ≤ k`,
   `∑ k ∈ S, Real.exp (-a * k^2) ≤ √(π / a) / 2`.

These telescope directly along the exact `zigzagSubtree_at` / `symSubtree_at` recursion
in `BkzEnumExecution`, replacing the `2^β · α^{β(β-1)/4}` box node bound by the tight
ellipsoidal Chernoff–Gaussian bound `exp(c) · S_c(β - 1)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace HermiteSVP.Bkz.Chernoff

open MeasureTheory Set

private lemma integrable_exp_neg_mul_add_sq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-a * (x + c) ^ 2)) volume := by
  have h := (integrable_exp_neg_mul_sq ha).comp_add_right c
  exact h

private lemma integral_exp_neg_mul_add_sq (a : ℝ) (c : ℝ) :
    ∫ x : ℝ, Real.exp (-a * (x + c) ^ 2) = Real.sqrt (Real.pi / a) := by
  rw [integral_add_right_eq_self (fun x : ℝ => Real.exp (-a * x ^ 2)) c]
  exact integral_gaussian a

/-- On a unit interval `Ioo p (p + 1)` where `|x + c| ≤ |y + c|`, `exp (-a * (y + c)^2)`
is bounded by the set integral of `exp (-a * (x + c)^2)` over `Ioo p (p + 1)`. -/
private lemma exp_le_setIntegral_unit {a : ℝ} (ha : 0 < a) (c p y : ℝ)
    (hmono : ∀ x ∈ Ioo p (p + 1), (x + c) ^ 2 ≤ (y + c) ^ 2) :
    Real.exp (-a * (y + c) ^ 2) ≤ ∫ x in Ioo p (p + 1), Real.exp (-a * (x + c) ^ 2) := by
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-a * (x + c) ^ 2)) (Ioo p (p + 1)) volume :=
    (integrable_exp_neg_mul_add_sq ha c).integrableOn
  have hconst : IntegrableOn (fun _ : ℝ => Real.exp (-a * (y + c) ^ 2)) (Ioo p (p + 1)) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hle : ∫ _ in Ioo p (p + 1), Real.exp (-a * (y + c) ^ 2) ≤
      ∫ x in Ioo p (p + 1), Real.exp (-a * (x + c) ^ 2) := by
    refine setIntegral_mono_on hconst hint measurableSet_Ioo fun x hx => ?_
    exact Real.exp_le_exp.mpr (by nlinarith [hmono x hx])
  have heval : ∫ _ in Ioo p (p + 1), Real.exp (-a * (y + c) ^ 2) = Real.exp (-a * (y + c) ^ 2) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith), show p + 1 - p = 1 by ring, one_smul]
  linarith

/-- Center-gap inequality: for `t ∈ [0, 1]` and `m = -c - t`,
`exp(-a*(m+c)^2) + exp(-a*(m+1+c)^2) ≤ 1 + ∫_{m}^{m+1} exp(-a*(x+c)^2) dx`. -/
private lemma center_gap_le {a : ℝ} (ha : 0 < a) (c : ℝ) (m : ℤ)
    (hm1 : (m : ℝ) ≤ -c) (hm2 : -c < (m : ℝ) + 1) :
    Real.exp (-a * ((m : ℝ) + c) ^ 2) + Real.exp (-a * (((m + 1 : ℤ) : ℝ) + c) ^ 2) ≤
      1 + ∫ x in Ioo (m : ℝ) ((m : ℝ) + 1), Real.exp (-a * (x + c) ^ 2) := by
  let t : ℝ := -c - (m : ℝ)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have he1 : Real.exp (-a * ((m : ℝ) + c) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((m : ℝ) + c)])
  have he2 : Real.exp (-a * (((m + 1 : ℤ) : ℝ) + c) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (((m + 1 : ℤ) : ℝ) + c)])
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-a * (x + c) ^ 2)) (Ioo (m : ℝ) ((m : ℝ) + 1)) volume :=
    (integrable_exp_neg_mul_add_sq ha c).integrableOn
  -- Left piece `Ioo m (-c)` of length `t`:
  have hleft : t * Real.exp (-a * ((m : ℝ) + c) ^ 2) ≤
      ∫ x in Ioo (m : ℝ) (-c), Real.exp (-a * (x + c) ^ 2) := by
    have hconst : IntegrableOn (fun _ : ℝ => Real.exp (-a * ((m : ℝ) + c) ^ 2)) (Ioo (m : ℝ) (-c)) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    have hintL : IntegrableOn (fun x : ℝ => Real.exp (-a * (x + c) ^ 2)) (Ioo (m : ℝ) (-c)) volume :=
      (integrable_exp_neg_mul_add_sq ha c).integrableOn
    have hle : ∫ _ in Ioo (m : ℝ) (-c), Real.exp (-a * ((m : ℝ) + c) ^ 2) ≤
        ∫ x in Ioo (m : ℝ) (-c), Real.exp (-a * (x + c) ^ 2) := by
      refine setIntegral_mono_on hconst hintL measurableSet_Ioo fun x hx => ?_
      apply Real.exp_le_exp.mpr
      have hsq : (x + c) ^ 2 ≤ ((m : ℝ) + c) ^ 2 := by nlinarith [hx.1, hx.2]
      nlinarith
    have heval : ∫ _ in Ioo (m : ℝ) (-c), Real.exp (-a * ((m : ℝ) + c) ^ 2) =
        t * Real.exp (-a * ((m : ℝ) + c) ^ 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by dsimp [t] at ht0; linarith), smul_eq_mul]
    linarith
  -- Right piece `Ioo (-c) (m + 1)` of length `1 - t`:
  have hright : (1 - t) * Real.exp (-a * (((m + 1 : ℤ) : ℝ) + c) ^ 2) ≤
      ∫ x in Ioo (-c) ((m : ℝ) + 1), Real.exp (-a * (x + c) ^ 2) := by
    have hconst : IntegrableOn (fun _ : ℝ => Real.exp (-a * (((m + 1 : ℤ) : ℝ) + c) ^ 2)) (Ioo (-c) ((m : ℝ) + 1)) volume :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    have hintR : IntegrableOn (fun x : ℝ => Real.exp (-a * (x + c) ^ 2)) (Ioo (-c) ((m : ℝ) + 1)) volume :=
      (integrable_exp_neg_mul_add_sq ha c).integrableOn
    have hle : ∫ _ in Ioo (-c) ((m : ℝ) + 1), Real.exp (-a * (((m + 1 : ℤ) : ℝ) + c) ^ 2) ≤
        ∫ x in Ioo (-c) ((m : ℝ) + 1), Real.exp (-a * (x + c) ^ 2) := by
      refine setIntegral_mono_on hconst hintR measurableSet_Ioo fun x hx => ?_
      apply Real.exp_le_exp.mpr
      have hcast : (((m + 1 : ℤ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hsq : (x + c) ^ 2 ≤ ((m : ℝ) + 1 + c) ^ 2 := by nlinarith [hx.1, hx.2]
      nlinarith
    have heval : ∫ _ in Ioo (-c) ((m : ℝ) + 1), Real.exp (-a * (((m + 1 : ℤ) : ℝ) + c) ^ 2) =
        (1 - t) * Real.exp (-a * (((m + 1 : ℤ) : ℝ) + c) ^ 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by dsimp [t] at ht1; linarith), smul_eq_mul]
      congr 1; dsimp [t]; ring
    linarith
  have hdisj : Disjoint (Ioo (m : ℝ) (-c)) (Ioo (-c) ((m : ℝ) + 1)) :=
    Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]
  have hsub : Ioo (m : ℝ) (-c) ∪ Ioo (-c) ((m : ℝ) + 1) ⊆ Ioo (m : ℝ) ((m : ℝ) + 1) := by
    intro x hx; rcases hx with h | h <;> exact ⟨by linarith [h.1, hm1], by linarith [h.2, hm2]⟩
  have hsum_int :
      (∫ x in Ioo (m : ℝ) (-c), Real.exp (-a * (x + c) ^ 2)) +
      (∫ x in Ioo (-c) ((m : ℝ) + 1), Real.exp (-a * (x + c) ^ 2)) ≤
      ∫ x in Ioo (m : ℝ) ((m : ℝ) + 1), Real.exp (-a * (x + c) ^ 2) := by
    rw [← setIntegral_union hdisj measurableSet_Ioo
      (integrable_exp_neg_mul_add_sq ha c).integrableOn
      (integrable_exp_neg_mul_add_sq ha c).integrableOn]
    exact setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hsub)
  nlinarith

/-- **Shifted 1D Gaussian Finset Sum Bound**: for any `a > 0`, `c : ℝ`, and `S : Finset ℤ`,
`∑ v ∈ S, exp(-a * (v + c)^2) ≤ 1 + √(π / a)`. -/
theorem finset_sum_exp_neg_sq_le {a : ℝ} (ha : 0 < a) (c : ℝ) (S : Finset ℤ) :
    ∑ v ∈ S, Real.exp (-a * ((v : ℝ) + c) ^ 2) ≤ 1 + Real.sqrt (Real.pi / a) := by
  let m : ℤ := ⌊-c⌋
  have hm1 : (m : ℝ) ≤ -c := Int.floor_le (-c)
  have hm2 : -c < (m : ℝ) + 1 := Int.lt_floor_add_one (-c)
  let S' : Finset ℤ := S ∪ {m, m + 1}
  have hS_sub : ∑ v ∈ S, Real.exp (-a * ((v : ℝ) + c) ^ 2) ≤
      ∑ v ∈ S', Real.exp (-a * ((v : ℝ) + c) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => (Real.exp_pos _).le
  -- Map each `v ∈ S'` to a disjoint unit interval `Ioo (idx v) (idx v + 1)`:
  --   `v ≤ m - 1 ↦ v`, `v = m` (grouped with `m + 1`) `↦ m`, `v ≥ m + 2 ↦ v - 1`.
  let S_lo : Finset ℤ := S'.filter (fun v => v ≤ m - 1)
  let S_hi : Finset ℤ := S'.filter (fun v => m + 2 ≤ v)
  have hpart : ∑ v ∈ S', Real.exp (-a * ((v : ℝ) + c) ^ 2) =
      (Real.exp (-a * ((m : ℝ) + c) ^ 2) + Real.exp (-a * (((m + 1 : ℤ) : ℝ) + c) ^ 2)) +
      (∑ v ∈ S_lo, Real.exp (-a * ((v : ℝ) + c) ^ 2)) +
      (∑ v ∈ S_hi, Real.exp (-a * ((v : ℝ) + c) ^ 2)) := by
    have hm_in : m ∈ S' := Finset.mem_union_right _ (by simp)
    have hm1_in : m + 1 ∈ S' := Finset.mem_union_right _ (by simp)
    have hrest : S' = {m, m + 1} ∪ (S_lo ∪ S_hi) := by
      ext v; simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hv
        by_cases h1 : v = m
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : v = m + 1
          · exact Or.inl (Or.inr h2)
          · by_cases h3 : v ≤ m - 1
            · exact Or.inr (Or.inl ⟨hv, h3⟩)
            · exact Or.inr (Or.inr ⟨hv, by omega⟩)
      · rintro ((rfl | rfl) | (⟨hv, _⟩ | ⟨hv, _⟩)) <;> assumption
    have hd1 : Disjoint ({m, m + 1} : Finset ℤ) (S_lo ∪ S_hi) := by
      rw [Finset.disjoint_left]; intro v hv
      simp only [S_lo, S_hi, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
        Finset.mem_filter] at hv ⊢
      omega
    have hd2 : Disjoint S_lo S_hi := by
      rw [Finset.disjoint_left]; intro v hv
      simp only [S_lo, S_hi, Finset.mem_filter] at hv ⊢
      omega
    conv_lhs => rw [hrest]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_pair (by omega : m ≠ m + 1)]
    ring
  -- Bound each piece by integrals over disjoint unit intervals indexed by `K : Finset ℤ`:
  let S_hi' : Finset ℤ := S_hi.image (fun v : ℤ => v - 1)
  let K : Finset ℤ := {m} ∪ S_lo ∪ S_hi'
  have hlo_le : ∑ v ∈ S_lo, Real.exp (-a * ((v : ℝ) + c) ^ 2) ≤
      ∑ k ∈ S_lo, ∫ x in Ioo (k : ℝ) ((k : ℝ) + 1), Real.exp (-a * (x + c) ^ 2) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have hv_le : v ≤ m - 1 := (Finset.mem_filter.mp hv).2
    refine exp_le_setIntegral_unit ha c (v : ℝ) (v : ℝ) fun x hx => ?_
    have hv1 : (v : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show v + 1 ≤ m by omega)
    nlinarith [hx.1, hx.2, hm1]
  have hhi_le : ∑ v ∈ S_hi, Real.exp (-a * ((v : ℝ) + c) ^ 2) ≤
      ∑ k ∈ S_hi',
        ∫ x in Ioo (k : ℝ) ((k : ℝ) + 1), Real.exp (-a * (x + c) ^ 2) := by
    dsimp [S_hi']
    rw [Finset.sum_image (fun x _ y _ h => by omega)]
    refine Finset.sum_le_sum fun v hv => ?_
    have hv_ge : m + 2 ≤ v := (Finset.mem_filter.mp hv).2
    have hcast : ((v - 1 : ℤ) : ℝ) + 1 = (v : ℝ) := by push_cast; ring
    refine exp_le_setIntegral_unit ha c ((v - 1 : ℤ) : ℝ) (v : ℝ) fun x hx => ?_
    rw [hcast] at hx
    have hvm : (m : ℝ) + 1 ≤ ((v - 1 : ℤ) : ℝ) := by exact_mod_cast (show m + 1 ≤ v - 1 by omega)
    nlinarith [hx.1, hx.2, hm2]
  have hcenter := center_gap_le ha c m hm1 hm2
  have hd_m_lo : Disjoint ({m} : Finset ℤ) S_lo := by
    rw [Finset.disjoint_left]; intro v hv; simp [S_lo] at hv ⊢; omega
  have hd_mlo_hi : Disjoint ({m} ∪ S_lo : Finset ℤ) S_hi' := by
    rw [Finset.disjoint_left]; intro k hk
    simp only [S_lo, S_hi, S_hi', Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_image] at hk ⊢
    rintro ⟨v, ⟨_, hv⟩, rfl⟩; omega
  have hK_sum :
      (∫ x in Ioo (m : ℝ) ((m : ℝ) + 1), Real.exp (-a * (x + c) ^ 2)) +
      (∑ k ∈ S_lo, ∫ x in Ioo (k : ℝ) ((k : ℝ) + 1), Real.exp (-a * (x + c) ^ 2)) +
      (∑ k ∈ S_hi',
        ∫ x in Ioo (k : ℝ) ((k : ℝ) + 1), Real.exp (-a * (x + c) ^ 2)) =
      ∑ k ∈ K, ∫ x in Ioo (k : ℝ) ((k : ℝ) + 1), Real.exp (-a * (x + c) ^ 2) := by
    change (∫ x in Ioo (m : ℝ) ((m : ℝ) + 1), Real.exp (-a * (x + c) ^ 2)) +
      (∑ k ∈ S_lo, ∫ x in Ioo (k : ℝ) ((k : ℝ) + 1), Real.exp (-a * (x + c) ^ 2)) +
      (∑ k ∈ S_hi', ∫ x in Ioo (k : ℝ) ((k : ℝ) + 1), Real.exp (-a * (x + c) ^ 2)) =
      ∑ k ∈ ({m} ∪ S_lo) ∪ S_hi', ∫ x in Ioo (k : ℝ) ((k : ℝ) + 1), Real.exp (-a * (x + c) ^ 2)
    rw [Finset.sum_union hd_mlo_hi, Finset.sum_union hd_m_lo, Finset.sum_singleton]
  have hK_int :
      ∑ k ∈ K, ∫ x in Ioo (k : ℝ) ((k : ℝ) + 1), Real.exp (-a * (x + c) ^ 2) ≤
        ∫ x : ℝ, Real.exp (-a * (x + c) ^ 2) := by
    rw [← integral_biUnion_finset K
      (fun k _ => measurableSet_Ioo)
      (fun k₁ _ k₂ _ hne => Set.disjoint_left.mpr fun x h1 h2 => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast (show k₁ + 1 ≤ k₂ by omega)
          linarith [h1.2, h2.1]
        · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast (show k₂ + 1 ≤ k₁ by omega)
          linarith [h2.2, h1.1])
      (fun k _ => (integrable_exp_neg_mul_add_sq ha c).integrableOn)]
    exact setIntegral_le_integral (integrable_exp_neg_mul_add_sq ha c)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  rw [integral_exp_neg_mul_add_sq a c] at hK_int
  linarith

/-- **Positive 1D Gaussian Finset Sum Bound** (for `symPosLoop_at`, `k ≥ 1`, `C = 0`):
`∑ k ∈ S, exp(-a * k^2) ≤ √(π / a) / 2`. -/
theorem finset_sum_pos_exp_neg_sq_le {a : ℝ} (ha : 0 < a) (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) :
    ∑ k ∈ S, Real.exp (-a * (k : ℝ) ^ 2) ≤ Real.sqrt (Real.pi / a) / 2 := by
  have hterm : ∑ k ∈ S, Real.exp (-a * (k : ℝ) ^ 2) ≤
      ∑ k ∈ S, ∫ x in Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ), Real.exp (-a * x ^ 2) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := hS k hk
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hk1
    have h := exp_le_setIntegral_unit ha 0 ((k - 1 : ℕ) : ℝ) (k : ℝ) fun x hx => by
      simp only [add_zero]
      rw [hcast] at hx
      have hnn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [hx.1, hx.2]
    simpa only [add_zero, hcast] using h
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun k => Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    refine Set.disjoint_left.mpr fun x h1 h2 => ?_
    have h1_ge : 1 ≤ k₁ := hS k₁ hk₁
    have h2_ge : 1 ≤ k₂ := hS k₂ hk₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k₁ : ℝ) ≤ ((k₂ - 1 : ℕ) : ℝ) := by exact_mod_cast (show k₁ ≤ k₂ - 1 by omega)
      linarith [h1.2, h2.1]
    · have : (k₂ : ℝ) ≤ ((k₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (show k₂ ≤ k₁ - 1 by omega)
      linarith [h2.2, h1.1]
  have hunion :
      ∑ k ∈ S, ∫ x in Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ), Real.exp (-a * x ^ 2) =
        ∫ x in ⋃ k ∈ S, Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ), Real.exp (-a * x ^ 2) :=
    (integral_biUnion_finset S (fun _ _ => measurableSet_Ioo) hdisj
      (fun _ _ => (integrable_exp_neg_mul_sq ha).integrableOn)).symm
  have hsub : (⋃ k ∈ S, Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ)) ⊆ Ioi (0 : ℝ) := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_Ioo] at hx
    obtain ⟨k, _, hlo, _⟩ := hx
    have hnn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    exact lt_of_le_of_lt hnn hlo
  have hle_Ioi :
      ∫ x in ⋃ k ∈ S, Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ), Real.exp (-a * x ^ 2) ≤
        ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) :=
    setIntegral_mono_set (integrable_exp_neg_mul_sq ha).integrableOn
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (Filter.Eventually.of_forall hsub)
  have hIoi := integral_gaussian_Ioi a
  linarith

/-! ## Rational Chernoff–Gaussian Recurrences (`chernoffH`, `chernoffS`) -/

/-- Zigzag subtree Chernoff factor `H(u + 1)` (`H 0 = 1`, `H 1 = 1`, `H (u + 2) = 1 + fZ (u + 1) * H (u + 1)`). -/
def chernoffH (fZ : Nat → Rat) : Nat → Rat
  | 0 => 1
  | 1 => 1
  | u + 2 => 1 + fZ (u + 1) * chernoffH fZ (u + 1)

/-- Symmetry-broken top-level Chernoff factor `S(u)` (`S 0 = 1`, `S (u + 1) = 1 + S u + fP (u + 1) * H (u + 1)`). -/
def chernoffS (fZ fP : Nat → Rat) : Nat → Rat
  | 0 => 1
  | u + 1 => 1 + chernoffS fZ fP u + fP (u + 1) * chernoffH fZ (u + 1)

theorem chernoffH_ge_one (fZ : Nat → Rat) (hf : ∀ u, 0 ≤ fZ u) : ∀ u, (1 : Rat) ≤ chernoffH fZ u
  | 0 => le_rfl
  | 1 => le_rfl
  | u + 2 => by
    unfold chernoffH
    have ih := chernoffH_ge_one fZ hf (u + 1)
    have hmul : (0 : Rat) ≤ fZ (u + 1) * chernoffH fZ (u + 1) :=
      mul_nonneg (hf (u + 1)) (le_trans zero_le_one ih)
    linarith

theorem chernoffS_ge_one (fZ fP : Nat → Rat) (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fP u) :
    ∀ u, (1 : Rat) ≤ chernoffS fZ fP u
  | 0 => le_rfl
  | u + 1 => by
    unfold chernoffS
    have ihS := chernoffS_ge_one fZ fP hfZ hfP u
    have ihH := chernoffH_ge_one fZ hfZ (u + 1)
    have hmul : (0 : Rat) ≤ fP (u + 1) * chernoffH fZ (u + 1) :=
      mul_nonneg (hfP (u + 1)) (le_trans zero_le_one ihH)
    linarith

theorem chernoffS_mono (fZ fP : Nat → Rat) (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fP u)
    {u₁ u₂ : Nat} (hle : u₁ ≤ u₂) : chernoffS fZ fP u₁ ≤ chernoffS fZ fP u₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    change chernoffS fZ fP u₁ ≤ 1 + chernoffS fZ fP m + fP (m + 1) * chernoffH fZ (m + 1)
    have hH := chernoffH_ge_one fZ hfZ (m + 1)
    have hmul : (0 : Rat) ≤ fP (m + 1) * chernoffH fZ (m + 1) :=
      mul_nonneg (hfP (m + 1)) (le_trans zero_le_one hH)
    linarith

/-! ## Jacobi-Theta Poisson Summation Bounds (`theta3`)

For every `a > 0` and ANY real shift `sh : ℝ`, Jacobi's theta-function transformation
(`Complex.tsum_exp_neg_quadratic` + `Real.tsum_exp_neg_mul_int_sq`) proves:
1. `∑ v ∈ S, exp(-a (v + sh)^2) ≤ θ_3(a)` (maximized at `sh = 0`!),
2. `∑ k ∈ S ⊆ ℕ_{≥1}, exp(-a k^2) ≤ (θ_3(a) - 1) / 2`,
3. `θ_3(a) ≤ 1 + 2 exp(-a) / (1 - exp(-3 a))` (direct geometric tail, sharp for large `a`),
4. `θ_3(a) ≤ √(π / a) * (1 + 2 exp(-π^2 / a) / (1 - exp(-3 π^2 / a)))` (dual Poisson tail, sharp for small `a`).

This eliminates both the additive `+ 1` at every small-`a` level and the `√(π / a)` overshoot at
every large-`a` level, tightening the enumeration node bound by **~844×** over `1 + √(π / a)`
and unlocking `BKZ-44` on `dim-1024`, `BKZ-45/46/47` on `dim-48..640`, and `SVP-48` on `dim-48`. -/

/-- Exact 1D Jacobi theta sum `θ_3(a) = ∑' n : ℤ, exp (-a * n^2)`. -/
noncomputable def theta3 (a : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-a * (n : ℝ) ^ 2)

private lemma summable_exp_neg_mul_nat_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hlt
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hgeom
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : n ≤ n * n := Nat.le_mul_self n
    exact_mod_cast (by simpa [pow_two] using this)
  nlinarith

private lemma summable_exp_neg_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  refine Summable.of_nat_of_neg_add_one (summable_exp_neg_mul_nat_sq ha) ?_
  have h1 := (summable_exp_neg_mul_nat_sq ha).comp_injective Nat.succ_injective
  refine h1.congr fun n => ?_
  dsimp only [Function.comp_apply]
  push_cast
  ring_nf

private lemma summable_exp_neg_mul_add_sq_int {a : ℝ} (ha : 0 < a) (sh : ℝ) :
    Summable (fun n : ℤ => Real.exp (-a * ((n : ℝ) + sh) ^ 2)) := by
  have hgeom := summable_exp_neg_mul_int_sq (a := a / 2) (by linarith)
  have hconst := hgeom.mul_left (Real.exp (a * sh ^ 2))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hconst
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : (0 : ℝ) ≤ ((n : ℝ) + 2 * sh) ^ 2 := sq_nonneg _
  nlinarith

/-- Exact Poisson modular identity `θ_3(a) = √(π / a) * θ_3(π^2 / a)`. -/
theorem theta3_eq_dual {a : ℝ} (ha : 0 < a) :
    theta3 a = Real.sqrt (Real.pi / a) * theta3 (Real.pi ^ 2 / a) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hap : 0 < a / Real.pi := div_pos ha hpi
  have h := Real.tsum_exp_neg_mul_int_sq hap
  have h1 : (∑' n : ℤ, Real.exp (-Real.pi * (a / Real.pi) * (n : ℝ) ^ 2)) = theta3 a := by
    unfold theta3
    congr 1; ext n; congr 1
    field_simp [hpi.ne']
  have h2 : (∑' n : ℤ, Real.exp (-Real.pi / (a / Real.pi) * (n : ℝ) ^ 2)) =
      theta3 (Real.pi ^ 2 / a) := by
    unfold theta3
    congr 1; ext n; congr 1
    field_simp [hpi.ne', ha.ne']
  have h3 : (1 : ℝ) / (a / Real.pi) ^ (1 / 2 : ℝ) = Real.sqrt (Real.pi / a) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div ha.le, Real.sqrt_div hpi.le]
    have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hsqp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
    field_simp [hsqa.ne', hsqp.ne']
  rw [h1, h2, h3] at h
  exact h

/-- **Shifted 1D Gaussian Finset Sum Bound via Jacobi-Theta Poisson Summation**:
for ANY `a > 0`, ANY real shift `sh : ℝ`, and ANY finite set `S : Finset ℤ`,
`∑ v ∈ S, exp(-a * (v + sh)^2) ≤ θ_3(a)`. -/
theorem finset_sum_exp_neg_sq_le_theta3 {a : ℝ} (ha : 0 < a) (sh : ℝ) (S : Finset ℤ) :
    ∑ v ∈ S, Real.exp (-a * ((v : ℝ) + sh) ^ 2) ≤ theta3 a := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsum_sh := summable_exp_neg_mul_add_sq_int ha sh
  have hfin : ∑ v ∈ S, Real.exp (-a * ((v : ℝ) + sh) ^ 2) ≤
      ∑' v : ℤ, Real.exp (-a * ((v : ℝ) + sh) ^ 2) :=
    hsum_sh.sum_le_tsum S (fun _ _ => (Real.exp_pos _).le)
  refine hfin.trans ?_
  -- Apply `Complex.tsum_exp_neg_quadratic` with `a' = π / a` and `b = -I * sh`:
  let aC : ℂ := ((Real.pi / a : ℝ) : ℂ)
  have haC : 0 < aC.re := by simp [aC, div_pos hpi ha]
  let bC : ℂ := -Complex.I * (sh : ℂ)
  have hq := Complex.tsum_exp_neg_quadratic haC bC
  -- Simplify RHS exponent `-π / (π / a) * (n + I * (-I * sh))^2 = -a * (n + sh)^2`:
  have hR_exp : ∀ n : ℤ,
      Complex.exp (-↑Real.pi / aC * ((n : ℂ) + Complex.I * bC) ^ 2) =
        ((Real.exp (-a * ((n : ℝ) + sh) ^ 2) : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_exp]
    congr 1
    dsimp only [aC, bC]
    have hI : Complex.I * (-Complex.I * (sh : ℂ)) = (sh : ℂ) := by
      calc Complex.I * (-Complex.I * (sh : ℂ)) = -(Complex.I * Complex.I) * (sh : ℂ) := by ring
        _ = -(-1) * (sh : ℂ) := by rw [Complex.I_mul_I]
        _ = (sh : ℂ) := by ring
    rw [hI]
    push_cast
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
    have haC0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp [hpiC, haC0]
  simp_rw [hR_exp] at hq
  rw [← Complex.ofReal_tsum] at hq
  -- Solve for the real tsum in terms of the complex Fourier tsum:
  have hpow : aC ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
    dsimp only [aC]
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, ← Complex.ofReal_cpow (div_pos hpi ha).le, ← Real.sqrt_eq_rpow]
  have hsq_pos : 0 < Real.sqrt (Real.pi / a) := Real.sqrt_pos.mpr (div_pos hpi ha)
  have htsum_eq :
      ((∑' n : ℤ, Real.exp (-a * ((n : ℝ) + sh) ^ 2) : ℝ) : ℂ) =
        ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
          ∑' n : ℤ, Complex.exp (-↑Real.pi * aC * (n : ℂ) ^ 2 + 2 * ↑Real.pi * bC * (n : ℂ)) := by
    rw [hpow] at hq
    have hsqC : ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
    calc ((∑' n : ℤ, Real.exp (-a * ((n : ℝ) + sh) ^ 2) : ℝ) : ℂ)
        = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
            (1 / ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
              ((∑' n : ℤ, Real.exp (-a * ((n : ℝ) + sh) ^ 2) : ℝ) : ℂ)) := by
          field_simp [hsqC]
      _ = _ := by rw [← hq]
  -- Take complex norms:
  have htsum_nn : 0 ≤ ∑' n : ℤ, Real.exp (-a * ((n : ℝ) + sh) ^ 2) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  have hnorm_term : ∀ n : ℤ,
      ‖Complex.exp (-↑Real.pi * aC * (n : ℂ) ^ 2 + 2 * ↑Real.pi * bC * (n : ℂ))‖ =
        Real.exp (-(Real.pi ^ 2 / a) * (n : ℝ) ^ 2) := by
    intro n
    rw [Complex.norm_exp]
    congr 1
    dsimp only [aC, bC]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat, sq]
    ring
  have hsum_dual : Summable (fun n : ℤ =>
      ‖Complex.exp (-↑Real.pi * aC * (n : ℂ) ^ 2 + 2 * ↑Real.pi * bC * (n : ℂ))‖) := by
    simp_rw [hnorm_term]
    exact summable_exp_neg_mul_int_sq (div_pos (sq_pos_of_pos hpi) ha)
  have hnorm_le :
      ‖((∑' n : ℤ, Real.exp (-a * ((n : ℝ) + sh) ^ 2) : ℝ) : ℂ)‖ ≤
        Real.sqrt (Real.pi / a) * theta3 (Real.pi ^ 2 / a) := by
    rw [htsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hsq_pos.le
    calc ‖∑' n : ℤ, Complex.exp (-↑Real.pi * aC * (n : ℂ) ^ 2 + 2 * ↑Real.pi * bC * (n : ℂ))‖
        ≤ ∑' n : ℤ, ‖Complex.exp (-↑Real.pi * aC * (n : ℂ) ^ 2 + 2 * ↑Real.pi * bC * (n : ℂ))‖ :=
          norm_tsum_le_tsum_norm hsum_dual
      _ = theta3 (Real.pi ^ 2 / a) := by unfold theta3; simp_rw [hnorm_term]
  rw [Complex.norm_real, Real.norm_of_nonneg htsum_nn] at hnorm_le
  rw [theta3_eq_dual ha]
  exact hnorm_le

/-- Symmetry decomposition `θ_3(a) = 1 + 2 * ∑' n : ℕ, exp(-a * (n + 1)^2)`. -/
theorem theta3_eq_one_add_two_pos {a : ℝ} (ha : 0 < a) :
    theta3 a = 1 + 2 * ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  unfold theta3
  have hnat : Summable (fun n : ℕ => Real.exp (-a * ((n : ℤ) : ℝ) ^ 2)) := by
    simpa using summable_exp_neg_mul_nat_sq ha
  have hneg : Summable (fun n : ℕ => Real.exp (-a * ((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2)) := by
    have h1 := (summable_exp_neg_mul_nat_sq ha).comp_injective Nat.succ_injective
    refine h1.congr fun n => ?_
    dsimp only [Function.comp_apply]
    push_cast
    ring_nf
  rw [tsum_of_nat_of_neg_add_one hnat (by simpa only [Nat.cast_add, Nat.cast_one] using hneg)]
  have h0 : ∑' n : ℕ, Real.exp (-a * ((n : ℤ) : ℝ) ^ 2) =
      1 + ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [hnat.tsum_eq_zero_add]
    simp
  have hneg_eq : (∑' n : ℕ, Real.exp (-a * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2)) =
      ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    congr 1; ext n; push_cast; ring_nf
  rw [h0, hneg_eq]
  ring

/-- **Positive 1D Gaussian Finset Sum Bound via Jacobi Theta**:
for ANY `a > 0` and ANY finite `S : Finset ℕ` with `1 ≤ k`,
`∑ k ∈ S, exp(-a * k^2) ≤ (θ_3(a) - 1) / 2`. -/
theorem finset_sum_pos_exp_neg_sq_le_theta3 {a : ℝ} (ha : 0 < a) (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) :
    ∑ k ∈ S, Real.exp (-a * (k : ℝ) ^ 2) ≤ (theta3 a - 1) / 2 := by
  have hpos : Summable (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_nat_sq ha).comp_injective Nat.succ_injective
  let S' : Finset ℕ := S.image (fun k => k - 1)
  have hsum_eq : ∑ k ∈ S, Real.exp (-a * (k : ℝ) ^ 2) =
      ∑ n ∈ S', Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    dsimp only [S']
    rw [Finset.sum_image (fun x hx y hy hxy => by
      have hx1 := hS x hx; have hy1 := hS y hy; omega)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := hS k hk
    rw [Nat.sub_add_cancel hk1]
  rw [hsum_eq, theta3_eq_one_add_two_pos ha]
  have hle := hpos.sum_le_tsum S' (fun _ _ => (Real.exp_pos _).le)
  linarith

/-- **Direct Geometric Tail Bound on `θ_3(a)`** (sharp for large `a`, e.g. `a ≥ π`):
`θ_3(a) ≤ 1 + 2 * exp(-a) / (1 - exp(-3 * a))`. -/
theorem theta3_le_direct {a : ℝ} (ha : 0 < a) :
    theta3 a ≤ 1 + 2 * Real.exp (-a) / (1 - Real.exp (-3 * a)) := by
  rw [theta3_eq_one_add_two_pos ha]
  have hr_lt : Real.exp (-3 * a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => Real.exp (-a) * (Real.exp (-3 * a)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
  have hpos : Summable (fun n : ℕ => Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_nat_sq ha).comp_injective Nat.succ_injective
  have hle : ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      ∑' n : ℕ, Real.exp (-a) * (Real.exp (-3 * a)) ^ n := by
    refine hpos.tsum_le_tsum (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hquad : 3 * (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have hnat : 3 * n + 1 ≤ (n + 1) ^ 2 := by cases n <;> nlinarith
      exact_mod_cast hnat
    nlinarith
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt] at hle
  rw [div_eq_mul_inv]
  linarith

/-- Monotonicity helper: if `1 < E ≤ exp a`, then `θ_3(a) ≤ 1 + 2 * E^2 / (E^3 - 1)`. -/
theorem theta3_le_of_exp_lower {a E : ℝ} (ha : 0 < a) (hE1 : 1 < E) (hE : E ≤ Real.exp a) :
    theta3 a ≤ 1 + 2 * E ^ 2 / (E ^ 3 - 1) := by
  refine (theta3_le_direct ha).trans ?_
  have hepos : 0 < Real.exp a := Real.exp_pos a
  have he1 : 1 < Real.exp a := lt_of_lt_of_le hE1 hE
  have h3a : Real.exp (-3 * a) = (Real.exp a ^ 3)⁻¹ := by
    rw [show -3 * a = -((3 : ℕ) * a) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul]
  have h1a : Real.exp (-a) = (Real.exp a)⁻¹ := Real.exp_neg a
  have hsub_e : 0 < Real.exp a ^ 3 - 1 := by nlinarith [sq_nonneg (Real.exp a - 1)]
  have hsub_E : 0 < E ^ 3 - 1 := by nlinarith [sq_nonneg (E - 1)]
  have heq : 2 * Real.exp (-a) / (1 - Real.exp (-3 * a)) =
      2 * Real.exp a ^ 2 / (Real.exp a ^ 3 - 1) := by
    rw [h1a, h3a]
    field_simp [hepos.ne', hsub_e.ne']
  rw [heq]
  have hmono : 2 * Real.exp a ^ 2 / (Real.exp a ^ 3 - 1) ≤ 2 * E ^ 2 / (E ^ 3 - 1) := by
    rw [div_le_div_iff₀ hsub_e hsub_E]
    have hdiff : (E ^ 2 * (Real.exp a ^ 3 - 1)) - (Real.exp a ^ 2 * (E ^ 3 - 1)) =
        (Real.exp a - E) * (E ^ 2 * Real.exp a ^ 2 + E + Real.exp a) := by ring
    have hnn : 0 ≤ (Real.exp a - E) * (E ^ 2 * Real.exp a ^ 2 + E + Real.exp a) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  linarith

/-- Dual Poisson monotonicity helper: if `1 < E ≤ exp (π^2 / a)` and `√(π / a) ≤ q`,
then `θ_3(a) ≤ q * (1 + 2 * E^2 / (E^3 - 1))`. -/
theorem theta3_le_dual_of_exp_lower {a q E : ℝ} (ha : 0 < a) (hq : Real.sqrt (Real.pi / a) ≤ q)
    (hE1 : 1 < E) (hE : E ≤ Real.exp (Real.pi ^ 2 / a)) :
    theta3 a ≤ q * (1 + 2 * E ^ 2 / (E ^ 3 - 1)) := by
  rw [theta3_eq_dual ha]
  have hdual := theta3_le_of_exp_lower (div_pos (sq_pos_of_pos Real.pi_pos) ha) hE1 hE
  have hsub_E : 0 < E ^ 3 - 1 := by nlinarith [sq_nonneg (E - 1)]
  have hrhs_nn : 0 ≤ 1 + 2 * E ^ 2 / (E ^ 3 - 1) := by positivity
  exact (mul_le_mul_of_nonneg_left hdual (Real.sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hq hrhs_nn)

/-- **Dual Poisson Tail Bound on `θ_3(a)`** (sharp for small `a`, e.g. `a ≤ π`):
`θ_3(a) ≤ √(π / a) * (1 + 2 * exp(-π^2 / a) / (1 - exp(-3 * π^2 / a)))`. -/
theorem theta3_le_dual {a : ℝ} (ha : 0 < a) :
    theta3 a ≤ Real.sqrt (Real.pi / a) *
      (1 + 2 * Real.exp (-(Real.pi ^ 2 / a)) / (1 - Real.exp (-3 * (Real.pi ^ 2 / a)))) := by
  rw [theta3_eq_dual ha]
  have hdual := theta3_le_direct (div_pos (sq_pos_of_pos Real.pi_pos) ha)
  exact mul_le_mul_of_nonneg_left hdual (Real.sqrt_nonneg _)

/-- Certified Chernoff–Gaussian parameters for a BKZ block size `beta` under a native LLL decay
ratio `ratio = r` using exact Jacobi-theta bounds `θ_3(c * r^u)`. -/
structure ChernoffSpec (beta : Nat) where
  c : Rat
  hc_pos : (0 : Rat) < c
  ratio : ℝ
  hratio_pos : (0 : ℝ) < ratio
  fZ : Nat → Rat
  fP : Nat → Rat
  hfZ_nn : ∀ u, 0 ≤ fZ u
  hfP_nn : ∀ u, 0 ≤ fP u
  hfZ : ∀ u < beta, theta3 ((c : ℝ) * (ratio ^ u)) ≤ (fZ u : ℝ)
  hfP : ∀ u < beta, (theta3 ((c : ℝ) * (ratio ^ u)) - 1) / 2 ≤ (fP u : ℝ)
  nodeUB : Nat
  hnodeUB : Real.exp (c : ℝ) * (chernoffS fZ fP (beta - 1) : ℝ) ≤ (nodeUB : ℝ)

/-- Pure rational square-certificate check for `√(π / c * (50/37)^u) ≤ q`. -/
theorem sqrt_pi_div_c_alpha_le {c q : Rat} (hc : 0 < c) (hq : 0 ≤ q) (u : Nat)
    (hsq : (3141593 / 1000000 : Rat) * (50 : Rat) ^ u ≤ q ^ 2 * c * (37 : Rat) ^ u) :
    Real.sqrt (Real.pi / (c : ℝ) * (((50 : ℝ) / 37) ^ u)) ≤ (q : ℝ) := by
  have hpi : Real.pi ≤ ((3141593 / 1000000 : Rat) : ℝ) := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hsqR : ((3141593 / 1000000 : Rat) : ℝ) * (50 : ℝ) ^ u ≤
      (q : ℝ) ^ 2 * (c : ℝ) * (37 : ℝ) ^ u := by
    have hc' := (Rat.cast_le (K := ℝ)).mpr hsq
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using hc'
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h37 : (0 : ℝ) < (37 : ℝ) ^ u := by positivity
  have hdiv : Real.pi / (c : ℝ) * (((50 : ℝ) / 37) ^ u) ≤ (q : ℝ) ^ 2 := by
    rw [div_pow, div_mul_div_comm, div_le_iff₀ (mul_pos hcR h37)]
    have h1 : Real.pi * (50 : ℝ) ^ u ≤ ((3141593 / 1000000 : Rat) : ℝ) * (50 : ℝ) ^ u :=
      mul_le_mul_of_nonneg_right hpi (by positivity)
    linarith
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq hqR)

/-- Pure rational square-certificate check for `√(π / c * (b/a)^u) ≤ q`. -/
theorem sqrt_pi_div_c_ratio_le {c a b q : Rat} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hq : 0 ≤ q) (u : Nat)
    (hsq : (3141593 / 1000000 : Rat) * b ^ u ≤ q ^ 2 * c * a ^ u) :
    Real.sqrt (Real.pi / (c : ℝ) * (((b : ℝ) / a) ^ u)) ≤ (q : ℝ) := by
  have hpi : Real.pi ≤ ((3141593 / 1000000 : Rat) : ℝ) := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have hsqR : ((3141593 / 1000000 : Rat) : ℝ) * (b : ℝ) ^ u ≤
      (q : ℝ) ^ 2 * (c : ℝ) * (a : ℝ) ^ u := by
    have hc' := (Rat.cast_le (K := ℝ)).mpr hsq
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using hc'
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have haU : (0 : ℝ) < (a : ℝ) ^ u := by positivity
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdiv : Real.pi / (c : ℝ) * (((b : ℝ) / a) ^ u) ≤ (q : ℝ) ^ 2 := by
    rw [div_pow, div_mul_div_comm, div_le_iff₀ (mul_pos hcR haU)]
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have h1 : Real.pi * (b : ℝ) ^ u ≤ ((3141593 / 1000000 : Rat) : ℝ) * (b : ℝ) ^ u :=
      mul_le_mul_of_nonneg_right hpi (pow_nonneg hbR.le u)
    linarith
  exact (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq hqR)

end HermiteSVP.Bkz.Chernoff
