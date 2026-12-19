import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds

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

/-- Certified Chernoff–Gaussian parameters for a BKZ block size `beta` under native `δ = 99/100`
(`α = 50/37`). Any valid `ChernoffSpec beta` immediately bounds the RV64IM enumeration tree by
`3 * enumNodeCycles cfg * ch.nodeUB + 64`. -/
structure ChernoffSpec (beta : Nat) where
  c : Rat
  hc_pos : (0 : Rat) < c
  fZ : Nat → Rat
  fP : Nat → Rat
  hfZ_nn : ∀ u, 0 ≤ fZ u
  hfP_nn : ∀ u, 0 ≤ fP u
  hfZ : ∀ u < beta, 1 + Real.sqrt (Real.pi / (c : ℝ) * (((50 : ℝ) / 37) ^ u)) ≤ (fZ u : ℝ)
  hfP : ∀ u < beta, Real.sqrt (Real.pi / (c : ℝ) * (((50 : ℝ) / 37) ^ u)) / 2 ≤ (fP u : ℝ)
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

end HermiteSVP.Bkz.Chernoff
