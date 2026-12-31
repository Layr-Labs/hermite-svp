module

public import Submission.Compressor.Dual.MathCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Max-Covolume Suffix Spread, Mode A Simultaneous Dual Transfer, and Dual Diagonal Capping

Covers:
1. `max_suffix_spread_of_isMax` / `exists_max_suffix_spread`: max-covolume suffix selection
   giving dual covolume improvement and two-sided spread `r a / r b ≤ q^(k - 1)`.
2. `embed_suffix_dual_vector`: exact dual-sublattice embedding via zero-padding
   `A⁻¹ᵀ (0, y) = (0, A_suf⁻¹ᵀ y) ∈ L^*` with identical Euclidean norm.
3. Mode A (Dual-to-Dual, zero matrix inversion): exact `Z⁻¹ᵀ = (1 + F)⁻¹ᵀ (s⁻¹ • A⁻¹ᵀ)`,
   two-sided norm bounds, determinant transfer, and end-to-end Dual HSVP transfer.
4. Dual Diagonal Capping (`d_i = min 1 (τ / r_i) ≤ 1`): exact dual lifting soundness
   `‖A⁻¹ᵀ y‖ ≤ ‖A_cap⁻¹ᵀ y‖`, dual covolume factor, spread reduction, and combined Mode A transfer.
-/

open Matrix
open scoped Matrix RealInnerProductSpace

namespace Compressor.Dual

@[expose] public section

-- =====================================================================
-- 1. Max-Covolume Suffix Spread (`max_suffix_spread`)
-- =====================================================================

/-- Embed a suffix index `j : Fin (t - s₀)` into `Fin t` as `s₀ + j`. -/
def suffixIdx {t : ℕ} (s₀ : ℕ) (hs₀ : s₀ ≤ t) (j : Fin (t - s₀)) : Fin t :=
  ⟨s₀ + j.val, by omega⟩

/-- Product of `r_i` over the suffix `[s₀, t)`. -/
def suffixProd {t : ℕ} (r : Fin t → ℝ) (s₀ : ℕ) : ℝ :=
  ∏ i ∈ Finset.Ico s₀ t, if h : i < t then r ⟨i, h⟩ else 1

/-- Primal geometric mean `(∏_{i=s₀}^{t-1} r_i)^(1/(t - s₀))` of the suffix `[s₀, t)`. -/
noncomputable def suffixScale {t : ℕ} (r : Fin t → ℝ) (s₀ : ℕ) : ℝ :=
  rootDet (suffixProd r s₀) (t - s₀)

/-- Dual geometric mean `(∏_{i=s₀}^{t-1} r_i⁻¹)^(1/(t - s₀))` of the suffix `[s₀, t)`. -/
noncomputable def dualSuffixScale {t : ℕ} (r : Fin t → ℝ) (s₀ : ℕ) : ℝ :=
  rootDet (∏ i ∈ Finset.Ico s₀ t, if h : i < t then (r ⟨i, h⟩)⁻¹ else 1) (t - s₀)

theorem suffixProd_pos {t : ℕ} (r : Fin t → ℝ) (hr : ∀ i, 0 < r i) (s₀ : ℕ) :
    0 < suffixProd r s₀ := by
  refine Finset.prod_pos fun i hi => ?_
  have hit : i < t := (Finset.mem_Ico.mp hi).2
  rw [dite_eq_left hit]
  exact hr ⟨i, hit⟩

theorem suffixProd_eq_fin_prod {t : ℕ} (r : Fin t → ℝ) {s₀ : ℕ} (hs₀ : s₀ ≤ t) :
    suffixProd r s₀ = ∏ j : Fin (t - s₀), r (suffixIdx s₀ hs₀ j) := by
  unfold suffixProd
  symm
  refine Finset.prod_bij (fun j _ => s₀ + j.val) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by omega)
  · intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    exact ⟨⟨i - s₀, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro j _
    have hj : s₀ + j.val < t := by omega
    rw [dite_eq_left hj]
    rfl

theorem dualSuffixScale_eq_inv {t : ℕ} (r : Fin t → ℝ) (hr : ∀ i, 0 < r i) (s₀ : ℕ) :
    dualSuffixScale r s₀ = (suffixScale r s₀)⁻¹ := by
  unfold dualSuffixScale suffixScale
  have hprod : (∏ i ∈ Finset.Ico s₀ t, if h : i < t then (r ⟨i, h⟩)⁻¹ else 1) =
      (suffixProd r s₀)⁻¹ := by
    unfold suffixProd
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hit : i < t := (Finset.mem_Ico.mp hi).2
    rw [dite_eq_left hit, dite_eq_left hit]
  rw [hprod, rootDet_inv (suffixProd_pos r hr s₀).le]

/-- Exact integer-power comparison of suffix scales from squared products (no roots required). -/
theorem suffixScale_le_iff_prod_sq {t : ℕ} (r : Fin t → ℝ) (hr : ∀ i, 0 < r i)
    {s₁ s₂ : ℕ} (hs₁ : s₁ < t) (hs₂ : s₂ < t) :
    suffixScale r s₁ ≤ suffixScale r s₂ ↔
      (suffixProd r s₁ ^ 2) ^ (t - s₂) ≤ (suffixProd r s₂ ^ 2) ^ (t - s₁) := by
  have hp₁ : 0 < suffixProd r s₁ := suffixProd_pos r hr s₁
  have hp₂ : 0 < suffixProd r s₂ := suffixProd_pos r hr s₂
  have hk₁ : t - s₁ ≠ 0 := by omega
  have hk₂ : t - s₂ ≠ 0 := by omega
  have hs₁_nn : 0 ≤ suffixScale r s₁ := (rootDet_pos _ hp₁).le
  have hs₂_nn : 0 ≤ suffixScale r s₂ := (rootDet_pos _ hp₂).le
  have hexp : 2 * (t - s₁) * (t - s₂) ≠ 0 := by positivity
  have hpow₁ : (suffixScale r s₁) ^ (2 * (t - s₁) * (t - s₂)) = (suffixProd r s₁ ^ 2) ^ (t - s₂) := by
    unfold suffixScale
    rw [show 2 * (t - s₁) * (t - s₂) = (t - s₁) * 2 * (t - s₂) by ring,
      pow_mul, pow_mul, rootDet_pow_self hp₁.le hk₁]
  have hpow₂ : (suffixScale r s₂) ^ (2 * (t - s₁) * (t - s₂)) = (suffixProd r s₂ ^ 2) ^ (t - s₁) := by
    unfold suffixScale
    rw [show 2 * (t - s₁) * (t - s₂) = (t - s₂) * 2 * (t - s₁) by ring,
      pow_mul, pow_mul, rootDet_pow_self hp₂.le hk₂]
  rw [← hpow₁, ← hpow₂]
  exact (pow_le_pow_iff_left₀ hs₁_nn hs₂_nn hexp).symm

/-- **Max-Covolume Suffix Spread (Deterministic for any maximizer `s₀`):**
If `s₀ < t` maximizes `suffixScale r` over `Finset.range t`, and `r_i ≤ q * r_{i+1}` (`q ≥ 1`),
then with rank `k = t - s₀`:
(a) Dual covolume bound: `dualSuffixScale r s₀ ≤ dualSuffixScale r 0`.
(b) Two-sided spread bound: `r a ≤ q ^ (k - 1) * r b` (and `r a / r b ≤ q ^ (k - 1)`)
    for all `s₀ ≤ a, b < t`. -/
theorem max_suffix_spread_of_isMax {t : ℕ} (ht : 0 < t) (r : Fin t → ℝ) (hr : ∀ i, 0 < r i)
    {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩)
    {s₀ : ℕ} (hs₀ : s₀ < t)
    (hmax : ∀ s ∈ Finset.range t, suffixScale r s ≤ suffixScale r s₀) :
    dualSuffixScale r s₀ ≤ dualSuffixScale r 0 ∧
    (∀ (a b : Fin t), s₀ ≤ a.val → s₀ ≤ b.val →
      r a ≤ q ^ (t - s₀ - 1) * r b ∧ r a / r b ≤ q ^ (t - s₀ - 1)) := by
  have hq0 : 0 ≤ q := by linarith
  -- Chaining step bound: for u ≤ v < t, r u ≤ q^(v - u) * r v
  have hchain : ∀ (v : ℕ) (hv : v < t) (u : ℕ) (huv : u ≤ v),
      r ⟨u, by omega⟩ ≤ q ^ (v - u) * r ⟨v, hv⟩ := by
    intro v
    induction v with
    | zero =>
      intro hv u huv
      have hu : u = 0 := by omega
      subst hu
      simp
    | succ v ih =>
      intro hv u huv
      by_cases huv' : u ≤ v
      · calc r ⟨u, by omega⟩
            ≤ q ^ (v - u) * r ⟨v, by omega⟩ := ih (by omega) u huv'
          _ ≤ q ^ (v - u) * (q * r ⟨v + 1, hv⟩) :=
              mul_le_mul_of_nonneg_left (hstep v hv) (pow_nonneg hq0 _)
          _ = q ^ (v + 1 - u) * r ⟨v + 1, hv⟩ := by
              rw [show v + 1 - u = v - u + 1 by omega, pow_succ, mul_assoc]
      · have hu : u = v + 1 := by omega
        subst hu
        simp
  have hscale_pos : ∀ s < t, 0 < suffixScale r s := fun s _ =>
    rootDet_pos _ (suffixProd_pos r hr s)
  have hscale_pow : ∀ s < t, (suffixScale r s) ^ (t - s) = suffixProd r s := fun s hs =>
    rootDet_pow_self (suffixProd_pos r hr s).le (by omega)
  -- (a) Dual covolume bound from maximality at s = 0
  have hdual : dualSuffixScale r s₀ ≤ dualSuffixScale r 0 := by
    rw [dualSuffixScale_eq_inv r hr s₀, dualSuffixScale_eq_inv r hr 0]
    exact inv_anti₀ (hscale_pos 0 ht) (hmax 0 (Finset.mem_range.mpr ht))
  -- Key lower bound: suffixScale r s₀ ≤ r s₀ (from suffixScale r (s₀ + 1) ≤ suffixScale r s₀)
  have hfirst : suffixScale r s₀ ≤ r ⟨s₀, hs₀⟩ := by
    by_cases hlast : s₀ + 1 = t
    · have hprod1 : suffixProd r s₀ = r ⟨s₀, hs₀⟩ := by
        unfold suffixProd
        rw [show Finset.Ico s₀ t = {s₀} by ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega]
        simp [hs₀]
      have hk1 : t - s₀ = 1 := by omega
      have h1 := hscale_pow s₀ hs₀
      rw [hk1, pow_one, hprod1] at h1
      exact h1.le
    · have hs1 : s₀ + 1 < t := by omega
      have hle1 : suffixScale r (s₀ + 1) ≤ suffixScale r s₀ :=
        hmax (s₀ + 1) (Finset.mem_range.mpr hs1)
      have hprod_le : suffixProd r (s₀ + 1) ≤ (suffixScale r s₀) ^ (t - (s₀ + 1)) := by
        rw [← hscale_pow (s₀ + 1) hs1]
        exact pow_le_pow_left₀ (hscale_pos (s₀ + 1) hs1).le hle1 _
      have hsplit : suffixProd r s₀ = r ⟨s₀, hs₀⟩ * suffixProd r (s₀ + 1) := by
        unfold suffixProd
        rw [← Finset.mul_prod_erase _ _ (Finset.left_mem_Ico.mpr hs₀), dite_eq_left hs₀]
        congr 1
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext x
        simp only [Finset.mem_erase, Finset.mem_Ico]
        omega
      have hpow_split : (suffixScale r s₀) ^ (t - s₀) =
          suffixScale r s₀ * (suffixScale r s₀) ^ (t - (s₀ + 1)) := by
        conv_lhs => rw [show t - s₀ = (t - (s₀ + 1)) + 1 by omega, pow_succ, mul_comm]
      have hpos_pow : 0 < (suffixScale r s₀) ^ (t - (s₀ + 1)) :=
        pow_pos (hscale_pos s₀ hs₀) _
      apply le_of_mul_le_mul_right _ hpos_pow
      calc suffixScale r s₀ * (suffixScale r s₀) ^ (t - (s₀ + 1))
          = suffixProd r s₀ := by rw [← hpow_split, hscale_pow s₀ hs₀]
        _ = r ⟨s₀, hs₀⟩ * suffixProd r (s₀ + 1) := hsplit
        _ ≤ r ⟨s₀, hs₀⟩ * (suffixScale r s₀) ^ (t - (s₀ + 1)) :=
            mul_le_mul_of_nonneg_left hprod_le (hr ⟨s₀, hs₀⟩).le
  refine ⟨hdual, fun a b ha hb => ?_⟩
  have hmul : r a ≤ q ^ (t - s₀ - 1) * r b := by
    by_cases hab : a.val ≤ b.val
    · have h1 := hchain b.val b.isLt a.val hab
      have h2 : q ^ (b.val - a.val) ≤ q ^ (t - s₀ - 1) :=
        pow_le_pow_right₀ hq (by have := b.isLt; omega)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (hr b).le)
    · -- Case b < a: r a ≤ q^(t - 1 - a) * suffixScale r a ≤ q^(t - 1 - a) * suffixScale r s₀
      --            ≤ q^(t - 1 - a) * r s₀ ≤ q^(t - 1 - a + (b - s₀)) * r b ≤ q^(t - s₀ - 1) * r b
      have hprod_ge : (r a) ^ (t - a.val) ≤ (q ^ (t - 1 - a.val)) ^ (t - a.val) * suffixProd r a.val := by
        have hterm : ∀ i ∈ Finset.Ico a.val t,
            r a ≤ q ^ (t - 1 - a.val) * (if h : i < t then r ⟨i, h⟩ else 1) := fun i hi => by
          obtain ⟨hai, hit⟩ := Finset.mem_Ico.mp hi
          rw [dite_eq_left hit]
          have h1 := hchain i hit a.val hai
          have h2 : q ^ (i - a.val) ≤ q ^ (t - 1 - a.val) := pow_le_pow_right₀ hq (by omega)
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (hr ⟨i, hit⟩).le)
        calc (r a) ^ (t - a.val)
            = ∏ _i ∈ Finset.Ico a.val t, r a := by rw [Finset.prod_const, Nat.card_Ico]
          _ ≤ ∏ i ∈ Finset.Ico a.val t,
                (q ^ (t - 1 - a.val) * (if h : i < t then r ⟨i, h⟩ else 1)) :=
              Finset.prod_le_prod₀ (fun _ _ => (hr a).le) hterm
          _ = (q ^ (t - 1 - a.val)) ^ (t - a.val) * suffixProd r a.val := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]; rfl
      have hra_le_scale : r a ≤ q ^ (t - 1 - a.val) * suffixScale r a.val := by
        have hka : t - a.val ≠ 0 := by have := a.isLt; omega
        have hpow_rhs : (q ^ (t - 1 - a.val) * suffixScale r a.val) ^ (t - a.val) =
            (q ^ (t - 1 - a.val)) ^ (t - a.val) * suffixProd r a.val := by
          rw [mul_pow, hscale_pow a.val a.isLt]
        exact (pow_le_pow_iff_left₀ (hr a).le
          (mul_nonneg (pow_nonneg hq0 _) (hscale_pos a.val a.isLt).le) hka).mp
          (hprod_ge.trans_eq hpow_rhs.symm)
      have hscale_a_le : suffixScale r a.val ≤ suffixScale r s₀ :=
        hmax a.val (Finset.mem_range.mpr a.isLt)
      have hs0_le_b : r ⟨s₀, hs₀⟩ ≤ q ^ (b.val - s₀) * r b :=
        hchain b.val b.isLt s₀ hb
      calc r a
          ≤ q ^ (t - 1 - a.val) * suffixScale r a.val := hra_le_scale
        _ ≤ q ^ (t - 1 - a.val) * suffixScale r s₀ :=
            mul_le_mul_of_nonneg_left hscale_a_le (pow_nonneg hq0 _)
        _ ≤ q ^ (t - 1 - a.val) * r ⟨s₀, hs₀⟩ :=
            mul_le_mul_of_nonneg_left hfirst (pow_nonneg hq0 _)
        _ ≤ q ^ (t - 1 - a.val) * (q ^ (b.val - s₀) * r b) :=
            mul_le_mul_of_nonneg_left hs0_le_b (pow_nonneg hq0 _)
        _ = q ^ (t - 1 - a.val + (b.val - s₀)) * r b := by rw [← mul_assoc, ← pow_add]
        _ ≤ q ^ (t - s₀ - 1) * r b :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hq (by have := a.isLt; have := b.isLt; omega)) (hr b).le
  exact ⟨hmul, (div_le_iff₀ (hr b)).mpr hmul⟩

/-- **Existence of a Max-Covolume Suffix with Two-Sided Spread Bound:**
For any `t ≥ 1`, positive `r : Fin t → ℝ` with `r_i ≤ q * r_{i+1}` (`q ≥ 1`),
there exists `s₀ < t` (rank `k = t - s₀ ≥ 1`) satisfying both the dual covolume bound
and the two-sided spread bound `r a / r b ≤ q^(k - 1)`. -/
theorem exists_max_suffix_spread {t : ℕ} (ht : 0 < t) (r : Fin t → ℝ) (hr : ∀ i, 0 < r i)
    {q : ℝ} (hq : 1 ≤ q)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < t), r ⟨i, by omega⟩ ≤ q * r ⟨i + 1, hi⟩) :
    ∃ s₀, s₀ < t ∧
      dualSuffixScale r s₀ ≤ dualSuffixScale r 0 ∧
      (∀ (a b : Fin t), s₀ ≤ a.val → s₀ ≤ b.val →
        r a ≤ q ^ (t - s₀ - 1) * r b ∧ r a / r b ≤ q ^ (t - s₀ - 1)) := by
  obtain ⟨s₀, hs₀_mem, hmax⟩ := Finset.exists_max_image (Finset.range t) (suffixScale r)
    ⟨0, Finset.mem_range.mpr ht⟩
  have hs₀ : s₀ < t := Finset.mem_range.mp hs₀_mem
  obtain ⟨hdual, hspread⟩ := max_suffix_spread_of_isMax ht r hr hq hstep hs₀ hmax
  exact ⟨s₀, hs₀, hdual, hspread⟩

-- =====================================================================
-- 2. Suffix Block & Exact Dual-Sublattice Embedding
-- =====================================================================

/-- Trailing `(t - s₀) × (t - s₀)` suffix block of `A : Square t`. -/
def suffixBlock {t : ℕ} (A : Square t) (s₀ : ℕ) (hs₀ : s₀ ≤ t) : Square (t - s₀) :=
  A.submatrix (suffixIdx s₀ hs₀) (suffixIdx s₀ hs₀)

/-- Zero-pad a real vector `y : Space (t - s₀)` on the left with `s₀` zeros. -/
def padSuffix {t : ℕ} (s₀ : ℕ) (hs₀ : s₀ ≤ t) (y : Space (t - s₀)) : Space t :=
  WithLp.toLp 2 fun i : Fin t =>
    if h : s₀ ≤ i.val then y ⟨i.val - s₀, by omega⟩ else 0

/-- Zero-pad an integer vector `y : IntVec (t - s₀)` on the left with `s₀` zeros. -/
def padSuffixInt {t : ℕ} (s₀ : ℕ) (hs₀ : s₀ ≤ t) (y : IntVec (t - s₀)) : IntVec t :=
  fun i : Fin t => if h : s₀ ≤ i.val then y ⟨i.val - s₀, by omega⟩ else 0

theorem intCoords_padSuffixInt {t : ℕ} (s₀ : ℕ) (hs₀ : s₀ ≤ t) (y : IntVec (t - s₀)) :
    intCoords (padSuffixInt s₀ hs₀ y) = padSuffix s₀ hs₀ (intCoords y) := by
  ext i
  simp only [intCoords, padSuffixInt, padSuffix]
  split_ifs <;> simp

theorem padSuffixInt_ne_zero {t : ℕ} {s₀ : ℕ} (hs₀ : s₀ ≤ t) {y : IntVec (t - s₀)}
    (hy : y ≠ 0) : padSuffixInt s₀ hs₀ y ≠ 0 := by
  intro h
  apply hy
  funext j
  have hj := congrFun h (suffixIdx s₀ hs₀ j)
  dsimp only [padSuffixInt, suffixIdx, Pi.zero_apply] at hj
  rw [dite_eq_left (by omega)] at hj
  have hidx : (⟨s₀ + j.val - s₀, by omega⟩ : Fin (t - s₀)) = j := Fin.ext (by dsimp; omega)
  rwa [hidx] at hj

theorem suffixBlock_isUpperTriangular {t : ℕ} (A : Square t) (htri : A.IsUpperTriangular)
    (s₀ : ℕ) (hs₀ : s₀ ≤ t) : (suffixBlock A s₀ hs₀).IsUpperTriangular := by
  intro i j hij
  exact htri (show suffixIdx s₀ hs₀ j < suffixIdx s₀ hs₀ i by
    change s₀ + j.val < s₀ + i.val
    have : j.val < i.val := hij
    omega)

theorem suffixBlock_diag {t : ℕ} (A : Square t) (s₀ : ℕ) (hs₀ : s₀ ≤ t) (j : Fin (t - s₀)) :
    suffixBlock A s₀ hs₀ j j = A (suffixIdx s₀ hs₀ j) (suffixIdx s₀ hs₀ j) := rfl

theorem suffixBlock_det {t : ℕ} (A : Square t) (htri : A.IsUpperTriangular)
    (s₀ : ℕ) (hs₀ : s₀ ≤ t) :
    (suffixBlock A s₀ hs₀).det = suffixProd (fun i => A i i) s₀ := by
  rw [Matrix.det_of_isUpperTriangular (suffixBlock_isUpperTriangular A htri s₀ hs₀),
    suffixProd_eq_fin_prod (fun i => A i i) hs₀]
  rfl

theorem norm_padSuffix {t : ℕ} (s₀ : ℕ) (hs₀ : s₀ ≤ t) (u : Space (t - s₀)) :
    ‖padSuffix s₀ hs₀ u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hsplit : ∑ i : Fin t, (padSuffix s₀ hs₀ u i) ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin t => s₀ ≤ i.val), (padSuffix s₀ hs₀ u i) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : s₀ ≤ i.val
    · simp only [hi, ↓reduceIte]
    · simp [hi, padSuffix]
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun j _ => suffixIdx s₀ hs₀ j) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change s₀ ≤ s₀ + j.val; omega⟩
  · intro j₁ _ j₂ _ h
    have hv : s₀ + j₁.val = s₀ + j₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro i hi
    have hge : s₀ ≤ i.val := (Finset.mem_filter.mp hi).2
    have hilt : i.val < t := i.isLt
    exact ⟨⟨i.val - s₀, by omega⟩, Finset.mem_univ _, Fin.ext (by change s₀ + (i.val - s₀) = i.val; omega)⟩
  · intro j _
    change (u j) ^ 2 = (if h : s₀ ≤ s₀ + j.val then u ⟨s₀ + j.val - s₀, by omega⟩ else 0) ^ 2
    rw [dite_eq_left (by omega)]
    have hidx : (⟨s₀ + j.val - s₀, by omega⟩ : Fin (t - s₀)) = j := Fin.ext (by dsimp; omega)
    rw [hidx]

theorem action_transpose_padSuffix {t : ℕ} (A : Square t) (htri : A.IsUpperTriangular)
    (s₀ : ℕ) (hs₀ : s₀ ≤ t) (u : Space (t - s₀)) :
    action Aᵀ (padSuffix s₀ hs₀ u) = padSuffix s₀ hs₀ (action (suffixBlock A s₀ hs₀)ᵀ u) := by
  ext j
  rw [action_apply]
  by_cases hj : s₀ ≤ j.val
  · change ∑ i : Fin t, A i j * (if h : s₀ ≤ i.val then u ⟨i.val - s₀, by omega⟩ else 0) =
      if h : s₀ ≤ j.val then action (suffixBlock A s₀ hs₀)ᵀ u ⟨j.val - s₀, by omega⟩ else 0
    rw [dite_eq_left hj, action_apply]
    have hfilt : ∑ i : Fin t, A i j * (if h : s₀ ≤ i.val then u ⟨i.val - s₀, by omega⟩ else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin t => s₀ ≤ i.val),
          A i j * (if h : s₀ ≤ i.val then u ⟨i.val - s₀, by omega⟩ else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : s₀ ≤ i.val
      · simp only [hi, ↓reduceIte]
      · simp [hi]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun i' _ => suffixIdx s₀ hs₀ i') ?_ ?_ ?_ ?_
    · intro i' _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change s₀ ≤ s₀ + i'.val; omega⟩
    · intro i₁ _ i₂ _ h
      have hv : s₀ + i₁.val = s₀ + i₂.val := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro i hi
      have hge : s₀ ≤ i.val := (Finset.mem_filter.mp hi).2
      have hilt : i.val < t := i.isLt
      exact ⟨⟨i.val - s₀, by omega⟩, Finset.mem_univ _, Fin.ext (by change s₀ + (i.val - s₀) = i.val; omega)⟩
    · intro i' _
      have hjidx : suffixIdx s₀ hs₀ ⟨j.val - s₀, by omega⟩ = j :=
        Fin.ext (by change s₀ + (j.val - s₀) = j.val; omega)
      change A (suffixIdx s₀ hs₀ i') (suffixIdx s₀ hs₀ ⟨j.val - s₀, by omega⟩) * u i' =
        A (suffixIdx s₀ hs₀ i') j *
          (if h : s₀ ≤ s₀ + i'.val then u ⟨s₀ + i'.val - s₀, by omega⟩ else 0)
      rw [hjidx, dite_eq_left (by omega)]
      have hidx : (⟨s₀ + i'.val - s₀, by omega⟩ : Fin (t - s₀)) = i' := Fin.ext (by dsimp; omega)
      rw [hidx]
  · change ∑ i : Fin t, A i j * (if h : s₀ ≤ i.val then u ⟨i.val - s₀, by omega⟩ else 0) =
      if h : s₀ ≤ j.val then action (suffixBlock A s₀ hs₀)ᵀ u ⟨j.val - s₀, by omega⟩ else 0
    rw [dite_eq_right hj]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : s₀ ≤ i.val
    · have hji : j < i := by change j.val < i.val; omega
      rw [htri hji, zero_mul]
    · rw [dite_eq_right hi, mul_zero]

/-- **Exact Dual-Sublattice Embedding:**
For any upper-triangular `A : Square t` with positive diagonal and suffix block `A_suf = suffixBlock A s₀ hs₀`,
zero-padding any `y : IntVec (t - s₀)` gives `w = A⁻¹ᵀ (0, y) = (0, A_suf⁻¹ᵀ y) ∈ L(A)^*`
with identical Euclidean norm `‖w‖ = ‖A_suf⁻¹ᵀ y‖` (and `w ≠ 0` whenever `y ≠ 0`). -/
theorem embed_suffix_dual_vector {t : ℕ} (A : Square t) (htri : A.IsUpperTriangular)
    (hpos : ∀ i, 0 < A i i) (s₀ : ℕ) (hs₀ : s₀ ≤ t) (y : IntVec (t - s₀)) :
    let A_suf := suffixBlock A s₀ hs₀
    let w := action (A⁻¹)ᵀ (intCoords (padSuffixInt s₀ hs₀ y))
    w = padSuffix s₀ hs₀ (action (A_suf⁻¹)ᵀ (intCoords y)) ∧
    w ∈ dualLattice (realColumnLattice A) ∧
    ‖w‖ = ‖action (A_suf⁻¹)ᵀ (intCoords y)‖ ∧
    (y ≠ 0 → w ≠ 0) := by
  intro A_suf w
  have hA : A.det ≠ 0 := htri.det_ne_zero_iff.mpr fun i => (hpos i).ne'
  have hAsuf : A_suf.det ≠ 0 :=
    (suffixBlock_isUpperTriangular A htri s₀ hs₀).det_ne_zero_iff.mpr fun j =>
      (hpos (suffixIdx s₀ hs₀ j)).ne'
  have hunitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hunitS : IsUnit A_suf.det := isUnit_iff_ne_zero.mpr hAsuf
  set u := action (A_suf⁻¹)ᵀ (intCoords y)
  have hAt_pad : action Aᵀ (padSuffix s₀ hs₀ u) = padSuffix s₀ hs₀ (intCoords y) := by
    rw [action_transpose_padSuffix A htri s₀ hs₀ u]
    congr 1
    dsimp only [u]
    rw [← action_mul_apply, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul A_suf hunitS,
      Matrix.transpose_one, action_one]
  have hw_eq : w = padSuffix s₀ hs₀ u := by
    dsimp only [w]
    rw [intCoords_padSuffixInt, ← hAt_pad, ← action_mul_apply, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv A hunitA, Matrix.transpose_one, action_one]
  refine ⟨hw_eq, action_invTranspose_intCoords_mem_dualLattice A hA _, ?_, ?_⟩
  · rw [hw_eq, norm_padSuffix]
  · intro hy hw0
    have hdetT : (A⁻¹)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hA
    have hpad0 : intCoords (padSuffixInt s₀ hs₀ y) = 0 :=
      action_injective_of_det_ne_zero (A⁻¹)ᵀ hdetT (hw0.trans (map_zero _).symm)
    exact padSuffixInt_ne_zero hs₀ hy (intCoords_injective (hpad0.trans intCoords_zero.symm))

-- =====================================================================
-- 3. Mode A: Simultaneous Dual Transfer Theorem (ZERO Matrix Inversion)
-- =====================================================================

/-- Exact dual basis perturbation formula: if `Z = (1 + F) * (s • A)` with `‖F‖ ≤ η < 1`,
`s > 0`, `det A ≠ 0`, then `det Z ≠ 0` and `Z⁻¹ᵀ = (1 + F)⁻¹ᵀ * (s⁻¹ • A⁻¹ᵀ)`. -/
theorem dual_basis_perturbation_eq {k : ℕ} (A Z F : Square k) {s η : ℝ}
    (hs : 0 < s) (hA : A.det ≠ 0) (hZ : Z = (1 + F) * (s • A))
    (hF : ‖action F‖ ≤ η) (hη : η < 1) :
    Z.det ≠ 0 ∧ (Z⁻¹)ᵀ = ((1 + F)⁻¹)ᵀ * (s⁻¹ • (A⁻¹)ᵀ) := by
  have hFd : (1 + F).det ≠ 0 := perturbation_det_ne_zero F hF hη
  have hZd : Z.det ≠ 0 := by
    rw [hZ, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero hFd (mul_ne_zero (pow_ne_zero _ hs.ne') hA)
  have hunitZ : IsUnit Z.det := isUnit_iff_ne_zero.mpr hZd
  have hunitF : IsUnit (1 + F).det := isUnit_iff_ne_zero.mpr hFd
  have hunitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  refine ⟨hZd, ?_⟩
  have hZt_mul : Zᵀ * (((1 + F)⁻¹)ᵀ * (s⁻¹ • (A⁻¹)ᵀ)) = 1 := by
    have hZt : Zᵀ = (s • Aᵀ) * (1 + F)ᵀ := by
      rw [hZ, Matrix.transpose_mul, Matrix.transpose_smul]
    calc Zᵀ * (((1 + F)⁻¹)ᵀ * (s⁻¹ • (A⁻¹)ᵀ))
        = (s • Aᵀ) * ((1 + F)ᵀ * ((1 + F)⁻¹)ᵀ) * (s⁻¹ • (A⁻¹)ᵀ) := by
            rw [hZt]; simp only [Matrix.mul_assoc]
      _ = (s • Aᵀ) * 1 * (s⁻¹ • (A⁻¹)ᵀ) := by
            rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul (1 + F) hunitF, Matrix.transpose_one]
      _ = (s * s⁻¹) • (Aᵀ * (A⁻¹)ᵀ) := by
            rw [Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by
            rw [mul_inv_cancel₀ hs.ne', one_smul, ← Matrix.transpose_mul,
              Matrix.nonsing_inv_mul A hunitA, Matrix.transpose_one]
  have hinv_eq : (Z⁻¹)ᵀ = (Zᵀ)⁻¹ := Matrix.transpose_nonsing_inv Z
  rw [hinv_eq]
  have hunitZt : IsUnit Zᵀ.det := by rw [Matrix.det_transpose]; exact hunitZ
  calc Zᵀ⁻¹ = Zᵀ⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = Zᵀ⁻¹ * (Zᵀ * (((1 + F)⁻¹)ᵀ * (s⁻¹ • (A⁻¹)ᵀ))) := by rw [hZt_mul]
    _ = (Zᵀ⁻¹ * Zᵀ) * (((1 + F)⁻¹)ᵀ * (s⁻¹ • (A⁻¹)ᵀ)) := by rw [Matrix.mul_assoc]
    _ = ((1 + F)⁻¹)ᵀ * (s⁻¹ • (A⁻¹)ᵀ) := by rw [Matrix.nonsing_inv_mul Zᵀ hunitZt, Matrix.one_mul]

/-- Exact determinant formula for the perturbed dual basis `Z⁻¹ᵀ`. -/
theorem dual_det_perturbation_eq {k : ℕ} (A Z F : Square k) {s : ℝ}
    (hZ : Z = (1 + F) * (s • A)) :
    (Z⁻¹)ᵀ.det = (1 + F).det⁻¹ * s⁻¹ ^ k * (A⁻¹)ᵀ.det := by
  rw [Matrix.det_transpose, Matrix.det_transpose, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', hZ, Matrix.det_mul, Matrix.det_smul,
    Fintype.card_fin, mul_inv, mul_inv, inv_pow, mul_assoc]

/-- **Simultaneous Dual Norm Two-Sided Bounds:**
For `Z = (1 + F) * (s • A)` with `‖F‖ ≤ η < 1`, for EVERY `x : Space k`:
`(1 / (1 + η)) * s⁻¹ * ‖A⁻¹ᵀ x‖ ≤ ‖Z⁻¹ᵀ x‖ ≤ (1 / (1 - η)) * s⁻¹ * ‖A⁻¹ᵀ x‖`. -/
theorem dual_norm_two_sided_bounds {k : ℕ} (A Z F : Square k) {s η : ℝ}
    (hs : 0 < s) (hA : A.det ≠ 0) (hZ : Z = (1 + F) * (s • A))
    (hF : ‖action F‖ ≤ η) (hη : η < 1) (x : Space k) :
    (1 / (1 + η)) * s⁻¹ * ‖action (A⁻¹)ᵀ x‖ ≤ ‖action (Z⁻¹)ᵀ x‖ ∧
    ‖action (Z⁻¹)ᵀ x‖ ≤ (1 / (1 - η)) * s⁻¹ * ‖action (A⁻¹)ᵀ x‖ := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hF
  have hFt : ‖action Fᵀ‖ ≤ η := by rwa [norm_action_transpose]
  have hFd : (1 + F).det ≠ 0 := perturbation_det_ne_zero F hF hη
  have hunitF : IsUnit (1 + F).det := isUnit_iff_ne_zero.mpr hFd
  obtain ⟨_, hZinv⟩ := dual_basis_perturbation_eq A Z F hs hA hZ hF hη
  set u := action (Z⁻¹)ᵀ x
  set v := action (s⁻¹ • (A⁻¹)ᵀ) x
  have huv : action (1 + Fᵀ) u = v := by
    dsimp only [u, v]
    rw [hZinv, ← action_mul_apply]
    have h1 : (1 + Fᵀ) * ((1 + F)⁻¹)ᵀ = 1 := by
      have h1t : (1 : Square k) + Fᵀ = (1 + F)ᵀ := by
        rw [Matrix.transpose_add, Matrix.transpose_one]
      rw [h1t, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul (1 + F) hunitF, Matrix.transpose_one]
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hv_norm : ‖v‖ = s⁻¹ * ‖action (A⁻¹)ᵀ x‖ := by
    dsimp only [v]
    rw [action_smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  obtain ⟨hlo, hhi⟩ := perturbation_bounds Fᵀ hFt u
  rw [huv, hv_norm] at hlo hhi
  constructor
  · rw [mul_assoc, one_div_mul_eq_div, div_le_iff₀ (by linarith)]
    linarith
  · rw [mul_assoc, one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith

/-- Dual-to-Dual relative-error transfer on a single block:
`‖Z⁻¹ᵀ x‖ ≤ γ * det(Z⁻¹ᵀ)^(1/k)` implies `‖A⁻¹ᵀ x‖ ≤ ((1 + η)/(1 - η)) * γ * det(A⁻¹ᵀ)^(1/k)`. -/
theorem dual_transfer_of_relative_error {k : ℕ} (hk : k ≠ 0) (A Z F : Square k)
    {s η γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ) (hA : A.det ≠ 0)
    (hZ : Z = (1 + F) * (s • A)) (hF : ‖action F‖ ≤ η) (hη : η < 1)
    (x : Space k) (hshort : ‖action (Z⁻¹)ᵀ x‖ ≤ γ * rootDet |(Z⁻¹)ᵀ.det| k) :
    Z.det ≠ 0 ∧ ‖action (A⁻¹)ᵀ x‖ ≤ ((1 + η) / (1 - η)) * γ * rootDet |(A⁻¹)ᵀ.det| k := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hF
  obtain ⟨hZd, _⟩ := dual_basis_perturbation_eq A Z F hs hA hZ hF hη
  have hlo := (dual_norm_two_sided_bounds A Z F hs hA hZ hF hη x).1
  have hdet_eq := dual_det_perturbation_eq A Z F hZ
  have hdet_root : rootDet |(Z⁻¹)ᵀ.det| k ≤ (1 - η)⁻¹ * s⁻¹ * rootDet |(A⁻¹)ᵀ.det| k := by
    have hinv_det : |(1 + F).det⁻¹| = |(1 + F)⁻¹.det| := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    rw [hdet_eq, abs_mul, abs_mul, hinv_det,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs.le) _),
      rootDet_mul _ _ _ (mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hs.le) _))
        (abs_nonneg _),
      rootDet_mul _ _ _ (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hs.le) _),
      rootDet_pow (inv_nonneg.mpr hs.le) hk]
    have hFroot := perturbation_inv_det_root_le hk F hF hη
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hFroot (inv_nonneg.mpr hs.le))
      (rootDet_nonneg _ _ (abs_nonneg _))
  refine ⟨hZd, ?_⟩
  have hA_le : ‖action (A⁻¹)ᵀ x‖ ≤ (1 + η) * s * ‖action (Z⁻¹)ᵀ x‖ := by
    have hpos_den : 0 < (1 / (1 + η)) * s⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlo (show 0 ≤ (1 + η) * s by positivity)
    have hsimp : (1 + η) * s * ((1 / (1 + η)) * s⁻¹ * ‖action (A⁻¹)ᵀ x‖) = ‖action (A⁻¹)ᵀ x‖ := by
      field_simp [hs.ne', (show 1 + η ≠ 0 by linarith)]
    linarith
  calc ‖action (A⁻¹)ᵀ x‖
      ≤ (1 + η) * s * ‖action (Z⁻¹)ᵀ x‖ := hA_le
    _ ≤ (1 + η) * s * (γ * rootDet |(Z⁻¹)ᵀ.det| k) :=
        mul_le_mul_of_nonneg_left hshort (by positivity)
    _ ≤ (1 + η) * s * (γ * ((1 - η)⁻¹ * s⁻¹ * rootDet |(A⁻¹)ᵀ.det| k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdet_root hγ) (by positivity)
    _ = ((1 + η) / (1 - η)) * γ * rootDet |(A⁻¹)ᵀ.det| k := by
        field_simp [hs.ne', (show 1 - η ≠ 0 by linarith)]

/-- **End-to-End Mode A (Dual-to-Dual) HSVP Transfer Theorem:**
Given an upper-triangular basis `A : Square t` with positive diagonal, a suffix `s₀ < t`
satisfying the dual covolume bound `dualSuffixScale r s₀ ≤ dualSuffixScale r 0`
(for example from `exists_max_suffix_spread`), and a perturbed suffix `Z = (1 + F) * (s • A_suf)`
with `‖action F‖ ≤ η < 1`, ANY nonzero dual vector `y : IntVec (t - s₀)` satisfying
`‖Z⁻¹ᵀ y‖ ≤ γ * det(Z⁻¹ᵀ)^(1/k)` lifts directly via zero-padding `(0, y)` to
`w = A⁻¹ᵀ (0, y) ∈ L(A)^* \ {0}` with `‖w‖ ≤ ((1 + η)/(1 - η)) * γ * det(L(A)^*)^(1/t)`. -/
theorem modeA_dual_hsvp_transfer {t : ℕ} (ht : 0 < t) (A : Square t)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    {s₀ : ℕ} (hs₀ : s₀ < t)
    (hcovol : dualSuffixScale (fun i => A i i) s₀ ≤ dualSuffixScale (fun i => A i i) 0)
    (Z F : Square (t - s₀)) {s η γ : ℝ} (hs : 0 < s) (hγ : 0 ≤ γ)
    (hZ : Z = (1 + F) * (s • suffixBlock A s₀ hs₀.le))
    (hF : ‖action F‖ ≤ η) (hη : η < 1)
    (y : IntVec (t - s₀)) (hy : y ≠ 0)
    (hshort : ‖action (Z⁻¹)ᵀ (intCoords y)‖ ≤ γ * rootDet |(Z⁻¹)ᵀ.det| (t - s₀)) :
    let w := action (A⁻¹)ᵀ (intCoords (padSuffixInt s₀ hs₀.le y))
    w ∈ dualLattice (realColumnLattice A) ∧
    w ≠ 0 ∧
    ‖w‖ = ‖action ((suffixBlock A s₀ hs₀.le)⁻¹)ᵀ (intCoords y)‖ ∧
    ‖w‖ ≤ ((1 + η) / (1 - η)) * γ * rootDet |(A⁻¹)ᵀ.det| t := by
  intro w
  have hk : t - s₀ ≠ 0 := by omega
  let A_suf := suffixBlock A s₀ hs₀.le
  have hAsuf_det : A_suf.det ≠ 0 :=
    (suffixBlock_isUpperTriangular A htri s₀ hs₀.le).det_ne_zero_iff.mpr fun j =>
      (hpos (suffixIdx s₀ hs₀.le j)).ne'
  obtain ⟨_, hw_mem, hw_norm, hw_nz⟩ := embed_suffix_dual_vector A htri hpos s₀ hs₀.le y
  obtain ⟨_, htrans⟩ := dual_transfer_of_relative_error hk A_suf Z F hs hγ hAsuf_det hZ hF hη
    (intCoords y) hshort
  -- Connect rootDet |(A_suf⁻¹)ᵀ.det| (t - s₀) and rootDet |(A⁻¹)ᵀ.det| t to dualSuffixScale
  have hdet_suf : rootDet |(A_suf⁻¹)ᵀ.det| (t - s₀) = dualSuffixScale (fun i => A i i) s₀ := by
    have hdp : 0 < suffixProd (fun i => A i i) s₀ := suffixProd_pos _ hpos s₀
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      suffixBlock_det A htri s₀ hs₀.le, abs_inv, abs_of_pos hdp,
      dualSuffixScale_eq_inv _ hpos s₀, suffixScale, rootDet_inv hdp.le]
  have hdet_full : rootDet |(A⁻¹)ᵀ.det| t = dualSuffixScale (fun i => A i i) 0 := by
    have hdp : 0 < suffixProd (fun i => A i i) 0 := suffixProd_pos _ hpos 0
    have hAdet : A.det = suffixProd (fun i => A i i) 0 := by
      have h0 := suffixBlock_det A htri 0 (Nat.zero_le t)
      rw [Matrix.det_of_isUpperTriangular htri, suffixProd_eq_fin_prod (fun i => A i i) (Nat.zero_le t)]
      refine Finset.prod_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp [suffixIdx])
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      hAdet, abs_inv, abs_of_pos hdp, dualSuffixScale_eq_inv _ hpos 0, suffixScale,
      Nat.sub_zero, rootDet_inv hdp.le]
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hF
  refine ⟨hw_mem, hw_nz hy, hw_norm, ?_⟩
  rw [hw_norm]
  calc ‖action (A_suf⁻¹)ᵀ (intCoords y)‖
      ≤ ((1 + η) / (1 - η)) * γ * rootDet |(A_suf⁻¹)ᵀ.det| (t - s₀) := htrans
    _ ≤ ((1 + η) / (1 - η)) * γ * rootDet |(A⁻¹)ᵀ.det| t := by
        rw [hdet_suf, hdet_full]
        exact mul_le_mul_of_nonneg_left hcovol (by positivity)

-- =====================================================================
-- 4. Dual Diagonal Capping (`d_i = min 1 (τ / r_i) ≤ 1`)
-- =====================================================================

/-- Dual diagonal capping weights `d_i = min 1 (τ / r_i) ∈ (0, 1]`. -/
noncomputable def capDiag {k : ℕ} (r : Fin k → ℝ) (τ : ℝ) : Fin k → ℝ :=
  fun i => min 1 (τ / r i)

/-- Diagonally capped basis `A_cap = diag(d) * A`. -/
def dualCapMatrix {k : ℕ} (d : Fin k → ℝ) (A : Square k) : Square k :=
  Matrix.diagonal d * A

theorem capDiag_pos {k : ℕ} {r : Fin k → ℝ} (hr : ∀ i, 0 < r i) {τ : ℝ} (hτ : 0 < τ) (i : Fin k) :
    0 < capDiag r τ i :=
  lt_min zero_lt_one (div_pos hτ (hr i))

theorem capDiag_le_one {k : ℕ} (r : Fin k → ℝ) (τ : ℝ) (i : Fin k) :
    capDiag r τ i ≤ 1 :=
  min_le_left _ _

theorem capDiag_mul_self {k : ℕ} {r : Fin k → ℝ} (hr : ∀ i, 0 < r i) (τ : ℝ) (i : Fin k) :
    capDiag r τ i * r i = min (r i) τ := by
  unfold capDiag
  by_cases h : r i ≤ τ
  · have h1 : 1 ≤ τ / r i := (one_le_div (hr i)).mpr h
    rw [min_eq_left h1, one_mul, min_eq_left h]
  · push Not at h
    have h1 : τ / r i ≤ 1 := (div_le_one (hr i)).mpr h.le
    rw [min_eq_right h1, div_mul_cancel₀ _ (hr i).ne', min_eq_right h.le]

theorem dualCapMatrix_apply {k : ℕ} (d : Fin k → ℝ) (A : Square k) (i j : Fin k) :
    dualCapMatrix d A i j = d i * A i j := by
  simp [dualCapMatrix, Matrix.diagonal_mul]

theorem dualCapMatrix_isUpperTriangular {k : ℕ} (d : Fin k → ℝ) (A : Square k)
    (htri : A.IsUpperTriangular) : (dualCapMatrix d A).IsUpperTriangular := by
  intro i j hij
  rw [dualCapMatrix_apply, htri hij, mul_zero]

theorem dualCapMatrix_size_reduced {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, 0 ≤ d i)
    (A : Square k) {c : ℝ} (hsize : ∀ i j, i < j → |A i j| ≤ c * A i i) :
    ∀ i j, i < j → |dualCapMatrix d A i j| ≤ c * dualCapMatrix d A i i := by
  intro i j hij
  rw [dualCapMatrix_apply, dualCapMatrix_apply, abs_mul, abs_of_nonneg (hd i)]
  have h := mul_le_mul_of_nonneg_left (hsize i j hij) (hd i)
  linarith

theorem dualCapMatrix_det {k : ℕ} (d : Fin k → ℝ) (A : Square k) :
    (dualCapMatrix d A).det = (∏ i, d i) * A.det := by
  rw [dualCapMatrix, Matrix.det_mul, Matrix.det_diagonal]

theorem dualCapMatrix_invTranspose_eq {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, d i ≠ 0)
    (A : Square k) (hA : A.det ≠ 0) :
    ((dualCapMatrix d A)⁻¹)ᵀ = Matrix.diagonal (fun i => (d i)⁻¹) * (A⁻¹)ᵀ := by
  have hD_det : (Matrix.diagonal d).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  have hCap_det : (dualCapMatrix d A).det ≠ 0 := by
    rw [dualCapMatrix_det]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hd i) hA
  have hunitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hunitCap : IsUnit (dualCapMatrix d A).det := isUnit_iff_ne_zero.mpr hCap_det
  have hunitCapT : IsUnit (dualCapMatrix d A)ᵀ.det := by rw [Matrix.det_transpose]; exact hunitCap
  have hmul : (dualCapMatrix d A)ᵀ * (Matrix.diagonal (fun i => (d i)⁻¹) * (A⁻¹)ᵀ) = 1 := by
    have hDinv : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
      ext i j
      by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ (hd i)]
      · simp [h]
    calc (dualCapMatrix d A)ᵀ * (Matrix.diagonal (fun i => (d i)⁻¹) * (A⁻¹)ᵀ)
        = (Aᵀ * Matrix.diagonal d) * (Matrix.diagonal (fun i => (d i)⁻¹) * (A⁻¹)ᵀ) := by
            rw [dualCapMatrix, Matrix.transpose_mul, Matrix.diagonal_transpose]
      _ = Aᵀ * (Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹)) * (A⁻¹)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Aᵀ * (A⁻¹)ᵀ := by rw [hDinv, Matrix.mul_one]
      _ = 1 := by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hunitA, Matrix.transpose_one]
  rw [Matrix.transpose_nonsing_inv]
  calc (dualCapMatrix d A)ᵀ⁻¹
      = (dualCapMatrix d A)ᵀ⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (dualCapMatrix d A)ᵀ⁻¹ *
          ((dualCapMatrix d A)ᵀ * (Matrix.diagonal (fun i => (d i)⁻¹) * (A⁻¹)ᵀ)) := by rw [hmul]
    _ = ((dualCapMatrix d A)ᵀ⁻¹ * (dualCapMatrix d A)ᵀ) *
          (Matrix.diagonal (fun i => (d i)⁻¹) * (A⁻¹)ᵀ) := by rw [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (d i)⁻¹) * (A⁻¹)ᵀ := by
          rw [Matrix.nonsing_inv_mul _ hunitCapT, Matrix.one_mul]

/-- **Exact Dual Diagonal Capping Soundness:**
For `A_cap = diag(d) * A` with `0 < d_i ≤ 1`, EVERY vector `x : Space k` satisfies
`‖A⁻¹ᵀ x‖ ≤ ‖A_cap⁻¹ᵀ x‖`. -/
theorem dualCap_norm_soundness {k : ℕ} {d : Fin k → ℝ}
    (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    (A : Square k) (hA : A.det ≠ 0) (x : Space k) :
    ‖action (A⁻¹)ᵀ x‖ ≤ ‖action ((dualCapMatrix d A)⁻¹)ᵀ x‖ := by
  have hinv := dualCapMatrix_invTranspose_eq (fun i => (hd_pos i).ne') A hA
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, hinv, action_mul_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcoord : action (Matrix.diagonal (fun j => (d j)⁻¹)) (action (A⁻¹)ᵀ x) i =
      (d i)⁻¹ * action (A⁻¹)ᵀ x i := by
    simp [action_apply, Matrix.diagonal_apply]
  rw [hcoord, mul_pow]
  have h1 : (1 : ℝ) ≤ (d i)⁻¹ := (one_le_inv₀ (hd_pos i)).mpr (hd_le i)
  have hsq : (1 : ℝ) ≤ ((d i)⁻¹) ^ 2 := one_le_pow₀ h1
  nlinarith [sq_nonneg (action (A⁻¹)ᵀ x i)]

/-- Exact dual covolume scaling under diagonal capping:
`rootDet |(A_cap⁻¹)ᵀ.det| k = rootDet (∏ i, (d i)⁻¹) k * rootDet |(A⁻¹)ᵀ.det| k`. -/
theorem dualCap_rootDet_eq {k : ℕ} {d : Fin k → ℝ} (hd_pos : ∀ i, 0 < d i) (A : Square k) :
    rootDet |((dualCapMatrix d A)⁻¹)ᵀ.det| k =
      rootDet (∏ i, (d i)⁻¹) k * rootDet |(A⁻¹)ᵀ.det| k := by
  have hprod_pos : 0 < ∏ i, (d i)⁻¹ := Finset.prod_pos fun i _ => inv_pos.mpr (hd_pos i)
  rw [Matrix.det_transpose, Matrix.det_transpose, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', dualCapMatrix_det, mul_inv,
    ← Finset.prod_inv_distrib, abs_mul, abs_of_pos hprod_pos,
    rootDet_mul _ _ _ hprod_pos.le (abs_nonneg _)]

/-- **Dual Diagonal Capping Spread Reduction:**
With `d_i = min 1 (τ / r_i)`, the capped diagonals `r'_i = d_i * r_i = min r_i τ` satisfy
`r'_a / r'_b ≤ max 1 (τ / r_min)` for all `a, b : Fin k` whenever `0 < r_min ≤ r_j` for all `j`. -/
theorem dualCap_spread_reduction {k : ℕ} {r : Fin k → ℝ} (hr : ∀ i, 0 < r i)
    {τ r_min : ℝ} (hτ : 0 < τ) (hrmin_pos : 0 < r_min) (hrmin : ∀ j, r_min ≤ r j)
    (a b : Fin k) :
    let r' := fun i => capDiag r τ i * r i
    r' a / r' b ≤ max 1 (τ / r_min) ∧ r' a ≤ max 1 (τ / r_min) * r' b := by
  intro r'
  have hra : r' a = min (r a) τ := capDiag_mul_self hr τ a
  have hrb : r' b = min (r b) τ := capDiag_mul_self hr τ b
  have hrb_pos : 0 < r' b := by rw [hrb]; exact lt_min (hr b) hτ
  have hdiv : r' a / r' b ≤ max 1 (τ / r_min) := by
    rw [hra, hrb]
    by_cases h : τ ≤ r b
    · rw [min_eq_right h]
      exact ((div_le_one hτ).mpr (min_le_right _ _)).trans (le_max_left _ _)
    · push Not at h
      rw [min_eq_left h.le]
      calc min (r a) τ / r b
          ≤ τ / r b := div_le_div_of_nonneg_right (min_le_right _ _) (hr b).le
        _ ≤ τ / r_min := div_le_div_of_nonneg_left hτ.le hrmin_pos (hrmin b)
        _ ≤ max 1 (τ / r_min) := le_max_right _ _
  exact ⟨hdiv, (div_le_iff₀ hrb_pos).mp hdiv⟩

/-- **Combined Mode A + Dual Diagonal Capping + Fixed-Point Perturbation Transfer:**
If `A_cap = diag(d) * A_suf` (`0 < d_i ≤ 1`), `A_approx = (1 + E_fp) * A_cap` (`‖E_fp‖ ≤ η_fp`),
and `Z = (1 + F_round) * (s • A_approx)` (`‖F_round‖ ≤ η_round`) with
`η_tot = η_round + η_fp + η_round * η_fp < 1`, then any nonzero dual solution `y` for `Z`
lifts to `w = A⁻¹ᵀ (0, y) ∈ L(A)^* \ {0}` with
`‖w‖ ≤ ((1 + η_tot)/(1 - η_tot)) * (∏ d_i⁻¹)^(1/k) * γ * det(L(A)^*)^(1/t)`. -/
theorem modeA_capped_dual_hsvp_transfer {t : ℕ} (ht : 0 < t) (A : Square t)
    (htri : A.IsUpperTriangular) (hpos : ∀ i, 0 < A i i)
    {s₀ : ℕ} (hs₀ : s₀ < t)
    (hcovol : dualSuffixScale (fun i => A i i) s₀ ≤ dualSuffixScale (fun i => A i i) 0)
    (d : Fin (t - s₀) → ℝ) (hd_pos : ∀ i, 0 < d i) (hd_le : ∀ i, d i ≤ 1)
    (A_approx Z E_fp F_round : Square (t - s₀)) {s η_fp η_round γ : ℝ}
    (hs : 0 < s) (hγ : 0 ≤ γ)
    (hApprox : A_approx = (1 + E_fp) * dualCapMatrix d (suffixBlock A s₀ hs₀.le))
    (hZ : Z = (1 + F_round) * (s • A_approx))
    (hEfp : ‖action E_fp‖ ≤ η_fp) (hFround : ‖action F_round‖ ≤ η_round)
    (hη_tot : η_round + η_fp + η_round * η_fp < 1)
    (y : IntVec (t - s₀)) (hy : y ≠ 0)
    (hshort : ‖action (Z⁻¹)ᵀ (intCoords y)‖ ≤ γ * rootDet |(Z⁻¹)ᵀ.det| (t - s₀)) :
    let η_tot := η_round + η_fp + η_round * η_fp
    let w := action (A⁻¹)ᵀ (intCoords (padSuffixInt s₀ hs₀.le y))
    w ∈ dualLattice (realColumnLattice A) ∧
    w ≠ 0 ∧
    ‖w‖ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ *
      rootDet |(A⁻¹)ᵀ.det| t := by
  intro η_tot w
  have hk : t - s₀ ≠ 0 := by omega
  let A_suf := suffixBlock A s₀ hs₀.le
  let A_cap := dualCapMatrix d A_suf
  have hAsuf_det : A_suf.det ≠ 0 :=
    (suffixBlock_isUpperTriangular A htri s₀ hs₀.le).det_ne_zero_iff.mpr fun j =>
      (hpos (suffixIdx s₀ hs₀.le j)).ne'
  have hAcap_det : A_cap.det ≠ 0 := by
    rw [dualCapMatrix_det]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hd_pos i).ne') hAsuf_det
  obtain ⟨hcomp_eq, hcomp_norm⟩ := perturbation_compose F_round E_fp hFround hEfp
  have hZ_cap : Z = (1 + (F_round + E_fp + F_round * E_fp)) * (s • A_cap) := by
    rw [hZ, hApprox, ← Matrix.mul_smul, ← Matrix.mul_assoc, hcomp_eq]
  obtain ⟨_, hw_mem, hw_norm, hw_nz⟩ := embed_suffix_dual_vector A htri hpos s₀ hs₀.le y
  obtain ⟨_, htrans⟩ := dual_transfer_of_relative_error hk A_cap Z
    (F_round + E_fp + F_round * E_fp) hs hγ hAcap_det hZ_cap hcomp_norm hη_tot
    (intCoords y) hshort
  have hsound := dualCap_norm_soundness hd_pos hd_le A_suf hAsuf_det (intCoords y)
  have hdet_suf : rootDet |(A_suf⁻¹)ᵀ.det| (t - s₀) = dualSuffixScale (fun i => A i i) s₀ := by
    have hdp : 0 < suffixProd (fun i => A i i) s₀ := suffixProd_pos _ hpos s₀
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      suffixBlock_det A htri s₀ hs₀.le, abs_inv, abs_of_pos hdp,
      dualSuffixScale_eq_inv _ hpos s₀, suffixScale, rootDet_inv hdp.le]
  have hdet_full : rootDet |(A⁻¹)ᵀ.det| t = dualSuffixScale (fun i => A i i) 0 := by
    have hdp : 0 < suffixProd (fun i => A i i) 0 := suffixProd_pos _ hpos 0
    have hAdet : A.det = suffixProd (fun i => A i i) 0 := by
      rw [Matrix.det_of_isUpperTriangular htri, suffixProd_eq_fin_prod (fun i => A i i) (Nat.zero_le t)]
      refine Finset.prod_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by simp [suffixIdx])
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      hAdet, abs_inv, abs_of_pos hdp, dualSuffixScale_eq_inv _ hpos 0, suffixScale,
      Nat.sub_zero, rootDet_inv hdp.le]
  have hη_tot_nn : 0 ≤ η_tot := (norm_nonneg _).trans hcomp_norm
  have hprod_nn : 0 ≤ ∏ i, (d i)⁻¹ := Finset.prod_nonneg fun i _ => (inv_pos.mpr (hd_pos i)).le
  refine ⟨hw_mem, hw_nz hy, ?_⟩
  rw [hw_norm]
  calc ‖action (A_suf⁻¹)ᵀ (intCoords y)‖
      ≤ ‖action (A_cap⁻¹)ᵀ (intCoords y)‖ := hsound
    _ ≤ ((1 + η_tot) / (1 - η_tot)) * γ * rootDet |(A_cap⁻¹)ᵀ.det| (t - s₀) := htrans
    _ = ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ *
          rootDet |(A_suf⁻¹)ᵀ.det| (t - s₀) := by
        rw [dualCap_rootDet_eq hd_pos A_suf]; ring
    _ ≤ ((1 + η_tot) / (1 - η_tot)) * rootDet (∏ i, (d i)⁻¹) (t - s₀) * γ *
          rootDet |(A⁻¹)ᵀ.det| t := by
        rw [hdet_suf, hdet_full]
        exact mul_le_mul_of_nonneg_left hcovol (by
          have h1 : 0 ≤ rootDet (∏ i, (d i)⁻¹) (t - s₀) := rootDet_nonneg _ _ hprod_nn
          positivity)

end

end Compressor.Dual
