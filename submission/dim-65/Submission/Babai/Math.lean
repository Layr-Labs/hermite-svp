module

public import Submission.Babai.MathCore
public import Submission.Babai.MathCoding
public import Submission.Babai.MathLagrangian

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Project 3: Babai Compression — Complete Pure-Mathlib Interface (`Submission.Babai.Math`)

Re-exports `Submission.Babai.MathCore` and `Submission.Babai.MathCoding` and provides:
1. **Optimal-Octave Golomb-Rice Parameter Selection (`optimalGRShift`)** and the
   **Deterministic Euclidean-Ball Non-Overflow Theorem** achieving the exact general
   `heuristic-remover` slot-size formula:
   `B ≤ log₂(s^d / ∏ r_k) + ∑_k max(0, log₂(r_k / (c * s))) + (43/12 + eps_mu + log₂ c) * d`
   (for all `0 ≤ eps_mu ≤ 13/54`; at `eps_mu = 1/16`, `C = 175/48 + log₂ c ≈ 3.6458 + log₂ c`).
2. **General Golomb Non-Overflow Theorem** for arbitrary integer moduli `G_k ≥ 1`
   (`optimalGolombMod`, plus exact per-profile budget via `encodeVecGolomb_length_le_ball`).
3. **Bundled Black-Box Codec (`BabaiCodecParams`)** matching the locked contract with
   `heuristic-remover`: opaque canonical zero-padded `BitVec B` (and 64-bit word array),
   lossless round-trip, canonical bit-equality, and end-to-end deterministic Euclidean-ball
   non-overflow directly from size-reduction `|mu j k| ≤ 1/2` and dyadic precision `P`.
-/

@[expose] public section

namespace Submission.Babai

open Finset

/-! ## Section 1: Concavity Octave Lemma & Young's Inequality -/

/-- Exact octave tradeoff inequality via concavity of `Real.log`:
for every `θ ∈ [1, 2]`, `(4/3) / θ^2 + log₂ θ ≤ 4/3` (attained at both endpoints `θ = 1, 2`). -/
theorem octave_tradeoff_le {θ : ℝ} (hlo : 1 ≤ θ) (hhi : θ ≤ 2) :
    (4 / 3 : ℝ) / θ ^ 2 + Real.logb 2 θ ≤ 4 / 3 := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le zero_lt_one hlo
  have hθ2_pos : 0 < θ ^ 2 := sq_pos_of_pos hθ_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := 1 / θ ^ 2
  have ht_ge : (1 / 4 : ℝ) ≤ t := by
    dsimp only [t]
    rw [div_le_div_iff₀ (by norm_num) hθ2_pos]
    nlinarith
  have ht_le : t ≤ 1 := by
    dsimp only [t]
    rw [div_le_one hθ2_pos]
    nlinarith
  set lam : ℝ := (4 * t - 1) / 3
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; linarith
  have hlam1 : 0 ≤ 1 - lam := by dsimp only [lam]; linarith
  have hsum1 : (1 - lam) + lam = 1 := by ring
  have hcomb : (1 - lam) • (1 / 4 : ℝ) + lam • (1 : ℝ) = t := by
    simp only [smul_eq_mul, lam]
    ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn
  have hlog_ge : (1 - lam) • Real.log (1 / 4 : ℝ) + lam • Real.log (1 : ℝ) ≤ Real.log t := by
    have h := hconc.2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 4))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1)) hlam1 hlam0 hsum1
    rwa [hcomb] at h
  have hlog_quarter : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    have h4 : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
    rw [h4, Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hlog_t : Real.log t = -2 * Real.log θ := by
    dsimp only [t]
    rw [one_div, Real.log_inv, Real.log_pow]
    push_cast
    ring
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, hlog_quarter, hlog_t] at hlog_ge
  have hlogb_le : Real.logb 2 θ ≤ 1 - lam := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    linarith
  have h1sub : 1 - lam = 4 / 3 - (4 / 3 : ℝ) * t := by dsimp only [lam]; ring
  have ht_eq : (4 / 3 : ℝ) * t = (4 / 3 : ℝ) / θ ^ 2 := by dsimp only [t]; ring
  linarith

/-- Elementary AM-GM / Young inequality: for `λ > 0`, `2 * x * √y ≤ x^2 / λ + λ * y` (`0 ≤ y`). -/
theorem two_mul_sqrt_le_young {x y lam : ℝ} (hlam : 0 < lam) (hy : 0 ≤ y) :
    2 * x * Real.sqrt y ≤ x ^ 2 / lam + lam * y := by
  have hsq : 0 ≤ (x / Real.sqrt lam - Real.sqrt lam * Real.sqrt y) ^ 2 := sq_nonneg _
  have hsqrt_lam_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hsqrt_lam_sq : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
  have hsqrt_y_sq : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy
  have hexp : (x / Real.sqrt lam - Real.sqrt lam * Real.sqrt y) ^ 2 =
      x ^ 2 / lam - 2 * x * Real.sqrt y + lam * y := by
    have hne : Real.sqrt lam ≠ 0 := ne_of_gt hsqrt_lam_pos
    calc (x / Real.sqrt lam - Real.sqrt lam * Real.sqrt y) ^ 2
        = (x / Real.sqrt lam) ^ 2 - 2 * (x / Real.sqrt lam) * (Real.sqrt lam * Real.sqrt y) +
          (Real.sqrt lam * Real.sqrt y) ^ 2 := by ring
      _ = x ^ 2 / (Real.sqrt lam) ^ 2 - 2 * x * Real.sqrt y +
          (Real.sqrt lam) ^ 2 * (Real.sqrt y) ^ 2 := by
            rw [div_pow, mul_pow]
            congr 2
            field_simp [hne]
      _ = x ^ 2 / lam - 2 * x * Real.sqrt y + lam * y := by
            rw [hsqrt_lam_sq, hsqrt_y_sq]
  linarith

/-! ## Section 2: Optimal-Octave Golomb-Rice & Deterministic Euclidean-Ball Non-Overflow -/

/-- Optimal-octave Golomb-Rice shift `m_k` for Gram-Schmidt norm `r_k > 0`, target scale `s > 0`,
and ball radius ratio `c > 0` (`R ≤ c * √d * s`):
- `m_k = 0` when `r_k ≥ (3/2) * c * s`,
- `m_k = 1` when `c * s ≤ r_k < (3/2) * c * s`,
- `m_k = Nat.clog 2 ⌈c * s / r_k⌉₊ ≥ 1` when `r_k < c * s` (so `r_k * 2^(m_k) ∈ [c * s, 2 * c * s)`). -/
noncomputable def optimalGRShift (r_k s c : ℝ) : ℕ :=
  if (3 / 2 : ℝ) * c * s ≤ r_k then 0
  else if c * s ≤ r_k then 1
  else Nat.clog 2 ⌈c * s / r_k⌉₊

/-- Sharp pointwise octave bound for `optimalGRShift` (matching Young multiplier `α = 4/3`):
for ALL `r_k > 0`, `s > 0`, `c > 0`, `0 ≤ eps_mu ≤ 13/54`,
`3/4 + (4/3) * (c * s / (r_k * 2^m))^2 + (1 + 2 * eps_mu) / 2^m + m + 1
  ≤ max 0 (log₂(c * s / r_k)) + 43/12 + eps_mu`. -/
theorem optimalGRShift_pointwise_bound {r_k s c eps_mu : ℝ}
    (hr : 0 < r_k) (hs : 0 < s) (hc : 0 < c) (heps0 : 0 ≤ eps_mu) (heps : eps_mu ≤ 13 / 54) :
    let m := optimalGRShift r_k s c
    (3 / 4 : ℝ) + (4 / 3 : ℝ) * (c * s) ^ 2 * (1 / (r_k * (2 : ℝ) ^ m)) ^ 2 +
      (1 + 2 * eps_mu) / (2 : ℝ) ^ m + (m : ℝ) + 1 ≤
      max 0 (Real.logb 2 (c * s / r_k)) + (43 / 12 : ℝ) + eps_mu := by
  dsimp only [optimalGRShift]
  have hcs_pos : 0 < c * s := mul_pos hc hs
  split_ifs with h1 h2
  · -- Case 1: `(3/2) * c * s ≤ r_k`, `m = 0`
    simp only [pow_zero, mul_one, div_one, Nat.cast_zero, add_zero]
    have hθ : (3 / 2 : ℝ) ≤ r_k / (c * s) := by
      rw [le_div_iff₀ hcs_pos]; linarith
    have hinv : (c * s) ^ 2 * (1 / r_k) ^ 2 ≤ (4 / 9 : ℝ) := by
      have hsq : (9 / 4 : ℝ) ≤ (r_k / (c * s)) ^ 2 := by
        have : (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
        rw [this]
        exact sq_le_sq' (by linarith) hθ
      have hr2_pos : 0 < r_k ^ 2 := sq_pos_of_pos hr
      have hcs2_pos : 0 < (c * s) ^ 2 := sq_pos_of_pos hcs_pos
      rw [div_pow, le_div_iff₀ hcs2_pos] at hsq
      have heq : (c * s) ^ 2 * (1 / r_k) ^ 2 = (c * s) ^ 2 / r_k ^ 2 := by ring
      rw [heq, div_le_iff₀ hr2_pos]
      linarith
    have hmax : (0 : ℝ) ≤ max 0 (Real.logb 2 (c * s / r_k)) := le_max_left _ _
    linarith
  · -- Case 2: `c * s ≤ r_k < (3/2) * c * s`, `m = 1`
    simp only [pow_one, Nat.cast_one]
    have hinv : (c * s) ^ 2 * (1 / (r_k * 2)) ^ 2 ≤ (1 / 4 : ℝ) := by
      have hsq : (c * s) ^ 2 ≤ r_k ^ 2 := sq_le_sq' (by linarith) h2
      have heq : (c * s) ^ 2 * (1 / (r_k * 2)) ^ 2 = (c * s) ^ 2 / (4 * r_k ^ 2) := by ring
      rw [heq, div_le_iff₀ (by positivity)]
      linarith
    have hmax : (0 : ℝ) ≤ max 0 (Real.logb 2 (c * s / r_k)) := le_max_left _ _
    linarith
  · -- Case 3: `r_k < c * s`, `m = Nat.clog 2 ⌈c * s / r_k⌉₊ ≥ 1`
    set x : ℝ := c * s / r_k
    have hx_gt : 1 < x := (one_lt_div hr).mpr (lt_of_not_ge h2)
    have hceil_gt : 1 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hx_gt)
    set m : ℕ := Nat.clog 2 ⌈x⌉₊
    have hm_pos : 0 < m := Nat.clog_pos (by norm_num) hceil_gt
    have h2m_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      have h1 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_pos
      exact_mod_cast h1
    -- `θ = (2^m) / x ∈ [1, 2)`
    set θ : ℝ := (2 : ℝ) ^ m / x
    have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt
    have hθ_ge : 1 ≤ θ := by
      dsimp only [θ]
      rw [le_div_iff₀ hx_pos, one_mul]
      have hle_ceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      have hle_pow : (⌈x⌉₊ : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast Nat.le_pow_clog (by norm_num) ⌈x⌉₊
      linarith
    have hθ_le : θ ≤ 2 := by
      dsimp only [θ]
      rw [div_le_iff₀ hx_pos]
      have hpred_lt : 2 ^ (m - 1) < ⌈x⌉₊ := Nat.pow_pred_clog_lt_self 2 hceil_gt
      have hpred_r : ((2 ^ (m - 1) : ℕ) : ℝ) < x := Nat.lt_ceil.mp hpred_lt
      have hpow_eq : (2 : ℝ) ^ m = 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
        cases hm : m with
        | zero => omega
        | succ m' =>
          simp only [Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm]
      linarith
    have hoct := octave_tradeoff_le hθ_ge hθ_le
    have hinv_eq : (4 / 3 : ℝ) * (c * s) ^ 2 * (1 / (r_k * (2 : ℝ) ^ m)) ^ 2 =
        (4 / 3 : ℝ) / θ ^ 2 := by
      dsimp only [θ, x]
      have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [ne_of_gt hr, ne_of_gt hcs_pos, h2m_ne]
    have hlog_eq : (m : ℝ) = Real.logb 2 x + Real.logb 2 θ := by
      dsimp only [θ]
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [Real.logb_div (ne_of_gt h2m_pos) (ne_of_gt hx_pos),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      ring
    have heps_term : (1 + 2 * eps_mu) / (2 : ℝ) ^ m ≤ 1 / 2 + eps_mu := by
      have h1 : (1 + 2 * eps_mu) / (2 : ℝ) ^ m ≤ (1 + 2 * eps_mu) / 2 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) h2m_ge2
      linarith
    have hmax : Real.logb 2 x ≤ max 0 (Real.logb 2 x) := le_max_right _ _
    linarith

/-- **Deterministic Euclidean-Ball Non-Overflow Theorem (Optimal-Octave Golomb-Rice):**
For every `w : Fin d → ℤ` in the Euclidean ball `gsNorm r mu w ≤ c * √d * s` (with `c > 0, s > 0`,
`0 ≤ eps_mu ≤ 13/54`), the Golomb-Rice encoded bit-length satisfies the exact `heuristic-remover`
bound:
`length ≤ log₂(s^d / ∏ r_k) + ∑_k max(0, log₂(r_k / (c * s))) + (43/12 + eps_mu + log₂ c) * d`.
At `eps_mu = 1/16`, `43/12 + 1/16 = 175/48 ≈ 3.64583` bits/coord (+ `log₂ c`). -/
theorem encodeVecGR_optimal_length_le_formula {d : ℕ} (M : Fin d → Fin d → ℤ) {P : ℕ} (hP : 0 < P)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ)
    {s c eps_mu : ℝ} (hr : ∀ k, 0 < r k) (hs : 0 < s) (hc : 0 < c)
    (heps0 : 0 ≤ eps_mu) (heps : eps_mu ≤ 13 / 54)
    (hR : gsNorm r mu w ≤ c * Real.sqrt (d : ℝ) * s)
    (h_err : ∀ k : Fin d, |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) :
    ((encodeVecGolomb (fun k => 2 ^ optimalGRShift (r k) s c) (babaiEncodeQ M P w)).length : ℝ) ≤
      Real.logb 2 (s ^ d / ∏ k : Fin d, r k) +
      (∑ k : Fin d, max 0 (Real.logb 2 (r k / (c * s)))) +
      (43 / 12 + eps_mu + Real.logb 2 c) * (d : ℝ) := by
  let m : Fin d → ℕ := fun k => optimalGRShift (r k) s c
  have hball := encodeVecGolombRice_length_le_ball M hP r mu m w hr hR h_err
  -- Apply Young's inequality with `λ = (4/3) * (c * s)^2`
  have hlam_pos : 0 < (4 / 3 : ℝ) * (c * s) ^ 2 := by positivity
  have hy_nonneg : 0 ≤ ∑ k : Fin d, (1 / (r k * (2 : ℝ) ^ m k)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hyoung := two_mul_sqrt_le_young (x := c * Real.sqrt (d : ℝ) * s) hlam_pos hy_nonneg
  have hx2_div : (c * Real.sqrt (d : ℝ) * s) ^ 2 / ((4 / 3 : ℝ) * (c * s) ^ 2) =
      (3 / 4 : ℝ) * (d : ℝ) := by
    have hsq_d : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    have hcs_ne : (c * s) ^ 2 ≠ 0 := by positivity
    calc (c * Real.sqrt (d : ℝ) * s) ^ 2 / ((4 / 3 : ℝ) * (c * s) ^ 2)
        = ((c * s) ^ 2 * (Real.sqrt (d : ℝ)) ^ 2) / ((4 / 3 : ℝ) * (c * s) ^ 2) := by ring
      _ = ((c * s) ^ 2 * (d : ℝ)) / ((4 / 3 : ℝ) * (c * s) ^ 2) := by rw [hsq_d]
      _ = (3 / 4 : ℝ) * (d : ℝ) := by field_simp [hcs_ne]
  rw [hx2_div, Finset.mul_sum] at hyoung
  have h34_sum : (3 / 4 : ℝ) * (d : ℝ) = ∑ _ : Fin d, (3 / 4 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htotal :
      (3 / 4 : ℝ) * (d : ℝ) +
        (∑ k : Fin d, (4 / 3 : ℝ) * (c * s) ^ 2 * (1 / (r k * (2 : ℝ) ^ m k)) ^ 2) +
        (∑ k : Fin d, ((1 + 2 * eps_mu) / (2 : ℝ) ^ m k + (m k : ℝ) + 1)) ≤
      (∑ k : Fin d, max 0 (Real.logb 2 (c * s / r k))) + (43 / 12 + eps_mu) * (d : ℝ) := by
    rw [h34_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hconst_sum : (43 / 12 + eps_mu) * (d : ℝ) = ∑ _ : Fin d, (43 / 12 + eps_mu) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hconst_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hpt := optimalGRShift_pointwise_bound (hr k) hs hc heps0 heps
    dsimp only [m]
    linarith
  have hlog_id := sum_max_logb_eq r hr hs hc
  linarith

/-! ## Section 3: General Golomb Explicit Formula Bound -/

/-- General Golomb integer modulus `G_k ≥ 1` for Gram-Schmidt norm `r_k > 0`, scale `s > 0`,
and threshold multiplier `κ > 0`: `G_k = max 1 ⌈κ * s / r_k⌉₊`. -/
noncomputable def ceilGolombMod (r_k s κ : ℝ) : ℕ :=
  max 1 ⌈κ * s / r_k⌉₊

theorem ceilGolombMod_pos (r_k s κ : ℝ) : 0 < ceilGolombMod r_k s κ := by
  unfold ceilGolombMod
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- **Deterministic Euclidean-Ball Non-Overflow Theorem (General Golomb `G_k = max 1 ⌈κ s / r_k⌉₊`):**
For every `κ > 0`, `0 ≤ eps_mu ≤ 1/2`, and every `w` with `gsNorm r mu w ≤ c * √d * s`:
`length ≤ log₂(s^d / ∏ r_k) + ∑_k max(0, log₂(r_k / (κ * s))) + (2*c/κ + log₂ κ + 3/2 + eps_mu + golombOverhead) * d`.
(Note: for concrete profiles `(r_k)`, `encodeVecGolomb_length_le_ball` gives the even sharper
exact per-modulus budget without worst-case `G_k = 2` rounding slack.) -/
theorem encodeVecGolomb_ceil_length_le_formula {d : ℕ} (M : Fin d → Fin d → ℤ) {P : ℕ} (hP : 0 < P)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (w : Fin d → ℤ)
    {s c κ eps_mu : ℝ} (hr : ∀ k, 0 < r k) (hs : 0 < s) (hc : 0 ≤ c) (hκ : 0 < κ)
    (heps0 : 0 ≤ eps_mu) (heps : eps_mu ≤ 1 / 2)
    (hR : gsNorm r mu w ≤ c * Real.sqrt (d : ℝ) * s)
    (h_err : ∀ k : Fin d, |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) :
    ((encodeVecGolomb (fun k => ceilGolombMod (r k) s κ) (babaiEncodeQ M P w)).length : ℝ) ≤
      Real.logb 2 (s ^ d / ∏ k : Fin d, r k) +
      (∑ k : Fin d, max 0 (Real.logb 2 (r k / (κ * s)))) +
      (2 * c / κ + Real.logb 2 κ + 3 / 2 + eps_mu + golombOverhead) * (d : ℝ) := by
  let G : Fin d → ℕ := fun k => ceilGolombMod (r k) s κ
  have hGpos : ∀ k, 0 < G k := fun k => ceilGolombMod_pos (r k) s κ
  have hball := encodeVecGolomb_length_le_ball M hP r mu G w hr hGpos hR h_err
  -- Bound `r k * G k ≥ κ * s` for all `k`
  have hrG : ∀ k, κ * s ≤ r k * (G k : ℝ) := by
    intro k
    dsimp only [G, ceilGolombMod]
    by_cases hle : κ * s / r k ≤ 1
    · have h1 : κ * s ≤ r k := (div_le_one (hr k)).mp hle
      have hge1 : (1 : ℝ) ≤ (max 1 ⌈κ * s / r k⌉₊ : ℕ) := by exact_mod_cast le_max_left 1 _
      nlinarith [hr k]
    · have hceil : κ * s / r k ≤ (max 1 ⌈κ * s / r k⌉₊ : ℕ) := by
        have h1 : κ * s / r k ≤ (⌈κ * s / r k⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈κ * s / r k⌉₊ : ℝ) ≤ (max 1 ⌈κ * s / r k⌉₊ : ℕ) := by
          exact_mod_cast le_max_right 1 _
        linarith
      have hmul := (div_le_iff₀ (hr k)).mp hceil
      linarith
  -- Bound the Cauchy-Schwarz term `2 * R * √(∑ 1/(r_k G_k)^2) ≤ (2 * c / κ) * d`
  have hcs_bound : 2 * (c * Real.sqrt (d : ℝ) * s) *
      Real.sqrt (∑ k : Fin d, (1 / (r k * (G k : ℝ))) ^ 2) ≤ (2 * c / κ) * (d : ℝ) := by
    have hsum_le : ∑ k : Fin d, (1 / (r k * (G k : ℝ))) ^ 2 ≤ (d : ℝ) / (κ * s) ^ 2 := by
      have hterm : ∀ k : Fin d, (1 / (r k * (G k : ℝ))) ^ 2 ≤ 1 / (κ * s) ^ 2 := by
        intro k
        rw [div_pow, one_pow]
        exact one_div_le_one_div_of_le (sq_pos_of_pos (mul_pos hκ hs))
          (sq_le_sq' (by nlinarith [hr k, hrG k, mul_pos hκ hs]) (hrG k))
      calc ∑ k : Fin d, (1 / (r k * (G k : ℝ))) ^ 2
          ≤ ∑ _ : Fin d, (1 / (κ * s) ^ 2) := Finset.sum_le_sum fun k _ => hterm k
        _ = (d : ℝ) / (κ * s) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsqrt_le : Real.sqrt (∑ k : Fin d, (1 / (r k * (G k : ℝ))) ^ 2) ≤
        Real.sqrt (d : ℝ) / (κ * s) := by
      calc Real.sqrt (∑ k : Fin d, (1 / (r k * (G k : ℝ))) ^ 2)
          ≤ Real.sqrt ((d : ℝ) / (κ * s) ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = Real.sqrt (d : ℝ) / Real.sqrt ((κ * s) ^ 2) := Real.sqrt_div (Nat.cast_nonneg d) _
        _ = Real.sqrt (d : ℝ) / (κ * s) := by rw [Real.sqrt_sq (le_of_lt (mul_pos hκ hs))]
    calc 2 * (c * Real.sqrt (d : ℝ) * s) *
          Real.sqrt (∑ k : Fin d, (1 / (r k * (G k : ℝ))) ^ 2)
        ≤ 2 * (c * Real.sqrt (d : ℝ) * s) * (Real.sqrt (d : ℝ) / (κ * s)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (2 * c / κ) * (Real.sqrt (d : ℝ)) ^ 2 := by
            field_simp [ne_of_gt hκ, ne_of_gt hs]
      _ = (2 * c / κ) * (d : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg d)]
  -- Pointwise bound on `(1 + 2 * eps_mu) / G_k + log₂ G_k`
  have hpt : ∀ k : Fin d,
      (1 + 2 * eps_mu) / (G k : ℝ) + Real.logb 2 (G k : ℝ) ≤
        max 0 (Real.logb 2 (κ * s / r k)) + 3 / 2 + eps_mu := by
    intro k
    dsimp only [G, ceilGolombMod]
    by_cases hle : κ * s / r k ≤ 1
    · have hceil1 : ⌈κ * s / r k⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hle)
      have hG1 : max 1 ⌈κ * s / r k⌉₊ = 1 := max_eq_left hceil1
      rw [hG1]
      simp only [Nat.cast_one, div_one, Real.logb_one, add_zero]
      have hmax : (0 : ℝ) ≤ max 0 (Real.logb 2 (κ * s / r k)) := le_max_left _ _
      linarith
    · have hgt : 1 < κ * s / r k := lt_of_not_ge hle
      have hceil_ge2 : 2 ≤ ⌈κ * s / r k⌉₊ := by
        have : 1 < ⌈κ * s / r k⌉₊ := Nat.lt_ceil.mpr (by simpa using hgt)
        omega
      have hGeq : max 1 ⌈κ * s / r k⌉₊ = ⌈κ * s / r k⌉₊ := max_eq_right (by omega)
      rw [hGeq]
      have hG_ge2 : (2 : ℝ) ≤ (⌈κ * s / r k⌉₊ : ℝ) := by exact_mod_cast hceil_ge2
      have hG_lt2x : (⌈κ * s / r k⌉₊ : ℝ) ≤ 2 * (κ * s / r k) := by
        have hlt := Nat.ceil_lt_add_one (le_of_lt (lt_trans zero_lt_one hgt))
        linarith
      have hlog_le : Real.logb 2 (⌈κ * s / r k⌉₊ : ℝ) ≤ Real.logb 2 (κ * s / r k) + 1 := by
        have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hG_lt2x
        rw [Real.logb_mul (by norm_num) (ne_of_gt (lt_trans zero_lt_one hgt)),
          Real.logb_self_eq_one (by norm_num)] at h1
        linarith
      have heps_le : (1 + 2 * eps_mu) / (⌈κ * s / r k⌉₊ : ℝ) ≤ 1 / 2 + eps_mu := by
        have h1 := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ 1 + 2 * eps_mu)
          (by norm_num : (0 : ℝ) < 2) hG_ge2
        linarith
      have hmax : Real.logb 2 (κ * s / r k) ≤ max 0 (Real.logb 2 (κ * s / r k)) := le_max_right _ _
      linarith
  have hsum_pt : (∑ k : Fin d, ((1 + 2 * eps_mu) / (G k : ℝ) + Real.logb 2 (G k : ℝ) + golombOverhead)) ≤
      (∑ k : Fin d, max 0 (Real.logb 2 (κ * s / r k))) + (3 / 2 + eps_mu + golombOverhead) * (d : ℝ) := by
    have hconst : (3 / 2 + eps_mu + golombOverhead) * (d : ℝ) =
        ∑ _ : Fin d, (3 / 2 + eps_mu + golombOverhead) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    linarith [hpt k]
  have hlog_id := sum_max_logb_eq r hr hs hκ
  linarith

/-! ## Section 4: Bundled Black-Box Codec Interface (Locked `heuristic-remover` Contract) -/

/-- Bundled Babai-compression codec parameters (state) for dimension `d` and slot width `B` bits.
Matches the black-box contract with `heuristic-remover`: native integer basis coordinates
`w : Fin d → ℤ`, opaque canonical zero-padded `BitVec B`, and arbitrary positive Golomb moduli `G`
(including Golomb-Rice at `G k = 2 ^ m k`). -/
structure BabaiCodecParams (d : ℕ) where
  M : Fin d → Fin d → ℤ
  P : ℕ
  B : ℕ
  G : Fin d → ℕ
  hP : 0 < P
  hG : ∀ k, 0 < G k

namespace BabaiCodecParams

variable {d : ℕ} (st : BabaiCodecParams d)

/-- Opaque packed vector type (`B`-bit canonical zero-padded bitvector). -/
abbrev PackedVec := BitVec st.B

/-- Encode native basis coordinates `w : Fin d → ℤ` into an opaque canonical `PackedVec`. -/
def encode (w : Fin d → ℤ) : Option st.PackedVec :=
  encodePacked st.M st.P st.B st.G w

/-- Fast lossless decoder (stops after `d` coordinates; matches RV64IM decode). -/
def decodeFast (p : st.PackedVec) : Option (Fin d → ℤ) :=
  decodePackedFast st.M st.P st.B st.G p

/-- Canonical lossless decoder (also verifies all trailing padding bits are zero). -/
def decodeCanonical (p : st.PackedVec) : Option (Fin d → ℤ) :=
  decodePackedCanonical st.M st.P st.B st.G p

theorem decodeFast_encode {w : Fin d → ℤ} {p : st.PackedVec} (h : st.encode w = some p) :
    st.decodeFast p = some w :=
  decodePackedFast_encodePacked st.M st.P st.B st.G st.hG w p h

theorem decodeCanonical_encode {w : Fin d → ℤ} {p : st.PackedVec} (h : st.encode w = some p) :
    st.decodeCanonical p = some w :=
  decodePackedCanonical_encodePacked st.M st.P st.B st.G st.hG w p h

theorem encode_iff_decodeCanonical (w : Fin d → ℤ) (p : st.PackedVec) :
    st.encode w = some p ↔ st.decodeCanonical p = some w :=
  encodePacked_iff_decodePackedCanonical st.M st.P st.B st.G st.hG w p

theorem encode_canonical_eq {w₁ w₂ : Fin d → ℤ} {p₁ p₂ : st.PackedVec}
    (h1 : st.encode w₁ = some p₁) (h2 : st.encode w₂ = some p₂) :
    p₁ = p₂ ↔ w₁ = w₂ :=
  encodePacked_canonical_eq st.M st.P st.B st.G st.hG h1 h2

end BabaiCodecParams

/-- **End-to-End Size-Reduced Deterministic Euclidean-Ball Codec Theorem:**
Given ANY size-reduced basis profile `(r, mu)` (`r_min ≤ r_k`, `|mu j k| ≤ 1/2`), target scale
`s > 0`, Euclidean ball radius `R = c * √d * s` (`c > 0`), round-to-nearest dyadic matrix `M`
with precision `P > 0` satisfying `(3/2)^(d - 1) * (R / r_min) ≤ √5 * 2^P / 16`, and slot width
`B : ℕ` satisfying:
`log₂(s^d / ∏ r_k) + ∑_k max(0, log₂(r_k / (c * s))) + (175/48 + log₂ c) * d ≤ B`,
the optimal-octave Golomb-Rice codec `st`:
1. Succeeds deterministically (`st.encode w = some p`) for EVERY `w` with `‖B w‖_2 ≤ R`
   (ZERO overflows, ZERO heuristics),
2. Satisfies exact lossless round-trip `st.decodeFast p = some w` and `st.decodeCanonical p = some w`,
3. Satisfies canonical bit-equality `p₁ = p₂ ↔ w₁ = w₂` and exact bit-representation uniqueness. -/
theorem babai_end_to_end_size_reduced {d : ℕ} (M : Fin d → Fin d → ℤ) {P B : ℕ} (hP : 0 < P)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) {r_min s c : ℝ}
    (hrmin : 0 < r_min) (hr : ∀ k, r_min ≤ r k) (hs : 0 < s) (hc : 0 < c)
    (hmu : ∀ j k : Fin d, k < j → |mu j k| ≤ 1 / 2)
    (hM : ∀ j k : Fin d, k < j →
      |(M j k : ℝ) / (2 : ℝ) ^ P - mu j k| ≤ 1 / (2 : ℝ) ^ (P + 1))
    (hP_suff : (3 / 2 : ℝ) ^ (d - 1) * ((c * Real.sqrt (d : ℝ) * s) / r_min) ≤
      Real.sqrt 5 * (2 : ℝ) ^ P / 16)
    (hB : Real.logb 2 (s ^ d / ∏ k : Fin d, r k) +
      (∑ k : Fin d, max 0 (Real.logb 2 (r k / (c * s)))) +
      (175 / 48 + Real.logb 2 c) * (d : ℝ) ≤ (B : ℝ)) :
    let st : BabaiCodecParams d :=
      ⟨M, P, B, fun k => 2 ^ optimalGRShift (r k) s c, hP, fun _ => Nat.two_pow_pos _⟩
    ∀ w : Fin d → ℤ, gsNorm r mu w ≤ c * Real.sqrt (d : ℝ) * s →
      ∃ p : st.PackedVec,
        st.encode w = some p ∧ st.decodeFast p = some w ∧ st.decodeCanonical p = some w := by
  intro st w hR
  have hrpos : ∀ k, 0 < r k := fun k => lt_of_lt_of_le hrmin (hr k)
  have herr : ∀ k : Fin d,
      |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ 1 / 16 :=
    fun k => mu_approx_row_error_le_one_sixteenth M P r mu w hrmin hr hmu hR hM hP_suff k
  have hlen_real := encodeVecGR_optimal_length_le_formula M hP r mu w hrpos hs hc
    (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num : (1 / 16 : ℝ) ≤ 13 / 54) hR herr
  have hconst_eq : (43 / 12 + 1 / 16 + Real.logb 2 c : ℝ) = 175 / 48 + Real.logb 2 c := by ring
  rw [hconst_eq] at hlen_real
  have hlen_le : (encodeVecGolomb st.G (babaiEncodeQ M P w)).length ≤ B := by
    have hreal : ((encodeVecGolomb st.G (babaiEncodeQ M P w)).length : ℝ) ≤ (B : ℝ) :=
      hlen_real.trans hB
    exact_mod_cast hreal
  have hisSome : (st.encode w).isSome := by
    rw [BabaiCodecParams.encode, encodePacked_isSome_iff]
    exact hlen_le
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hisSome
  exact ⟨p, hp, st.decodeFast_encode hp, st.decodeCanonical_encode hp⟩

/-! ## Section 5: Bundled 2-Mode Pure-Shift Rice Codec (`2M-Adapt`, Winning Primary Codec) -/

/-- Bundled state for the winning primary codec (`2M-Adapt`: 2-Mode Pure-Shift Rice
`Unary + Shifted-3` with Adaptive Half-Shift, ZERO `DIVU`/`REMU`, matching `babai-design.md`). -/
structure Babai2MParams (d : ℕ) where
  M : Fin d → Fin d → ℤ
  P : ℕ
  B : ℕ
  ps : Fin d → RiceCoordParam
  hP : 0 < P

namespace Babai2MParams

variable {d : ℕ} (st : Babai2MParams d)

/-- Opaque canonical zero-padded `B`-bit `PackedVec`. -/
abbrev PackedVec := BitVec st.B

/-- Number of 64-bit words required to hold `PackedVec` (`ceil(B / 64)`). -/
def wordsPerVec : ℕ := (st.B + 63) / 64

/-- Encode native basis coordinates `w : Fin d → ℤ` into canonical zero-padded `PackedVec`. -/
def encode (w : Fin d → ℤ) : Option st.PackedVec :=
  encodePacked2M st.M st.P st.B st.ps w

/-- Fast lossless decoder (stops after `d` coordinates; matches RV64IM decode). -/
def decodeFast (p : st.PackedVec) : Option (Fin d → ℤ) :=
  decodePacked2MFast st.M st.P st.B st.ps p

/-- Canonical lossless decoder (also verifies all trailing padding bits are zero). -/
def decodeCanonical (p : st.PackedVec) : Option (Fin d → ℤ) :=
  decodePacked2MCanonical st.M st.P st.B st.ps p

theorem decodeFast_encode {w : Fin d → ℤ} {p : st.PackedVec} (h : st.encode w = some p) :
    st.decodeFast p = some w :=
  decodePacked2MFast_encodePacked2M st.M st.P st.B st.ps w p h

theorem decodeCanonical_encode {w : Fin d → ℤ} {p : st.PackedVec} (h : st.encode w = some p) :
    st.decodeCanonical p = some w :=
  decodePacked2MCanonical_encodePacked2M st.M st.P st.B st.ps w p h

theorem encode_iff_decodeCanonical (w : Fin d → ℤ) (p : st.PackedVec) :
    st.encode w = some p ↔ st.decodeCanonical p = some w :=
  encodePacked2M_iff_decodePacked2MCanonical st.M st.P st.B st.ps w p

theorem encode_canonical_eq {w₁ w₂ : Fin d → ℤ} {p₁ p₂ : st.PackedVec}
    (h1 : st.encode w₁ = some p₁) (h2 : st.encode w₂ = some p₂) :
    p₁ = p₂ ↔ w₁ = w₂ :=
  encodePacked2M_canonical_eq st.M st.P st.B st.ps h1 h2

end Babai2MParams

/-- **Per-Basis Exact `Nat.floor` Deterministic Non-Overflow Theorem (`2M-Adapt`):**
Using `B := Nat.floor (lam * R^2 + ∑_k coordPhi (ps k) (r k) lam eps_mu)` (saving 1 bit over
`ceil` with ZERO `+1` slack because bit-length is an integer!), every `w` with `‖B w‖_2 ≤ R`
encodes deterministically with zero overflow and exact canonical round-trip. -/
theorem babai2M_exact_floor_nonoverflow {d : ℕ} (M : Fin d → Fin d → ℤ) {P : ℕ} (hP : 0 < P)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) (ps : Fin d → RiceCoordParam)
    {R lam eps_mu : ℝ} (hr : ∀ k, 0 < r k) (hlam : 0 < lam)
    (heps0 : 0 ≤ eps_mu) (heps : eps_mu < 1 / 2)
    (hvalid : ∀ k, (ps k).shift = 0 → (ps k).mode = .unary ∧ (ps k).centered = true)
    (w : Fin d → ℤ) (hR : gsNorm r mu w ≤ R)
    (h_err : ∀ k : Fin d, |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu) :
    let X : ℝ := lam * R ^ 2 + ∑ k : Fin d, coordPhi (ps k) (r k) lam eps_mu
    let st : Babai2MParams d := ⟨M, P, Nat.floor X, ps, hP⟩
    (st.B : ℝ) ≤ X ∧
      ∃ p : st.PackedVec,
        st.encode w = some p ∧ st.decodeFast p = some w ∧ st.decodeCanonical p = some w := by
  intro X st
  have hlag := encodeVec2M_length_le_lagrangian M hP r mu ps w hr hlam heps0 heps hvalid hR h_err
  have hX0 : 0 ≤ X := le_trans (Nat.cast_nonneg _) hlag
  have hB_le : (st.B : ℝ) ≤ X := Nat.floor_le hX0
  have hlen_le : (encodeVec2M ps (babaiEncodeQOff M P (fun k => (ps k).offset P) w)).length ≤
      st.B := Nat.le_floor hlag
  have hisSome : (st.encode w).isSome := by
    rw [Babai2MParams.encode, encodePacked2M_isSome_iff]
    exact hlen_le
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hisSome
  exact ⟨hB_le, p, hp, st.decodeFast_encode hp, st.decodeCanonical_encode hp⟩

/-- **Headline End-to-End Size-Reduced Theorem (`2M-Adapt` + `Nat.floor`, ZERO `+1` Slack):**
Given ANY size-reduced basis profile `(r, mu)` (`0 < r_min ≤ r_k`, `|mu j k| ≤ 1/2`), target
scale `s > 0`, Euclidean ball radius `R = c * √d * s` (`c > 0`), error budget `0 < eps_mu ≤ 1/16`,
and round-to-nearest dyadic matrix `M` (`|(M j k)/2^P - mu j k| ≤ 1/2^(P+1)`) with precision
`(3/2)^(d-1) * (R / r_min) ≤ √5 * 2^P * eps_mu` (e.g. Tier-1 `P = 63` covers all `d ≤ 83, ρ ≤ 2^12`
at `eps_mu = 1/16`, and gives `eps_mu < 1/61` at `d = 80, ρ = 2^12`):
there exists a 2-Mode Adaptive-Half-Shift Rice state `st : Babai2MParams d` with slot width
`st.B = Nat.floor (log₂(s^d / ∏ r_k) + ∑_k max(0, log₂(r_k / ((c/2)*s))) + (log₂ c + twoModeC0 eps_mu)*d)`
satisfying:
1. **Exact `heuristic-remover` formula with ZERO `+1` slack for ALL `d`:**
   `(st.B : ℝ) ≤ log₂(s^d / ∏ r_k) + ∑_k max(0, log₂(r_k / ((c/2)*s))) + (log₂ c + twoModeC0 eps_mu)*d`
   (where `twoModeC0 eps_mu ≤ 107/36 ≈ 2.9722` when `eps_mu ≤ 1/64` and `≤ 379/126 < 3.008` when `eps_mu ≤ 1/16`).
2. **Deterministic Euclidean-ball non-overflow + lossless round-trip + canonical bit-equality:**
   for EVERY `w` with `‖B w‖_2 ≤ R`, `st.encode w = some p`, `st.decodeFast p = some w`,
   `st.decodeCanonical p = some w`, and `|w k| ≤ √((1/5)*(9/4)^(d-1-k) + 4/5) * (R / r_min)`. -/
theorem babai2M_end_to_end_size_reduced {d : ℕ} (M : Fin d → Fin d → ℤ) {P : ℕ} (hP : 0 < P)
    (r : Fin d → ℝ) (mu : Fin d → Fin d → ℝ) {r_min s c eps_mu : ℝ}
    (hrmin : 0 < r_min) (hr : ∀ k, r_min ≤ r k) (hs : 0 < s) (hc : 0 < c)
    (heps0 : 0 < eps_mu) (heps : eps_mu ≤ 1 / 16)
    (hmu : ∀ j k : Fin d, k < j → |mu j k| ≤ 1 / 2)
    (hM : ∀ j k : Fin d, k < j →
      |(M j k : ℝ) / (2 : ℝ) ^ P - mu j k| ≤ 1 / (2 : ℝ) ^ (P + 1))
    (hP_suff : (3 / 2 : ℝ) ^ (d - 1) * ((c * Real.sqrt (d : ℝ) * s) / r_min) ≤
      Real.sqrt 5 * (2 : ℝ) ^ P * eps_mu) :
    let X : ℝ :=
      Real.logb 2 (s ^ d / ∏ k : Fin d, r k) +
      (∑ k : Fin d, max 0 (Real.logb 2 (r k / ((c / 2) * s)))) +
      (Real.logb 2 c + twoModeC0 eps_mu) * (d : ℝ)
    ∃ ps : Fin d → RiceCoordParam,
      let st : Babai2MParams d := ⟨M, P, Nat.floor X, ps, hP⟩
      (st.B : ℝ) ≤ X ∧
      ∀ w : Fin d → ℤ, gsNorm r mu w ≤ c * Real.sqrt (d : ℝ) * s →
        (∀ k : Fin d, |(w k : ℝ)| ≤
          Real.sqrt ((1 / 5 : ℝ) * (9 / 4 : ℝ) ^ (d - 1 - k.val) + 4 / 5) *
            ((c * Real.sqrt (d : ℝ) * s) / r_min)) ∧
        ∃ p : st.PackedVec,
          st.encode w = some p ∧ st.decodeFast p = some w ∧ st.decodeCanonical p = some w := by
  intro X
  have hrpos : ∀ k, 0 < r k := fun k => lt_of_lt_of_le hrmin (hr k)
  obtain ⟨ps, _, hball⟩ := exists_twoMode_ball_formula M hP r mu hrpos hs hc (le_of_lt heps0) heps
  refine ⟨ps, ?_⟩
  dsimp only
  set st : Babai2MParams d := ⟨M, P, Nat.floor X, ps, hP⟩
  -- Prove `0 ≤ X` by instantiating `hball` at `w = 0`!
  have hzero_norm : gsNorm r mu (fun _ => 0) ≤ c * Real.sqrt (d : ℝ) * s := by
    have hgs0 : ∀ k, gsCoord r mu (fun _ => 0) k = 0 := by
      intro k; unfold gsCoord; simp
    have hnorm0 : gsNorm r mu (fun _ => 0) = 0 := by
      unfold gsNorm; simp [hgs0]
    rw [hnorm0]
    positivity
  have hzero_err : ∀ k : Fin d,
      |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * ((0 : ℤ) : ℝ)| ≤ eps_mu := by
    intro k; simp [le_of_lt heps0]
  have hX0 : 0 ≤ X := le_trans (Nat.cast_nonneg _) (hball (fun _ => 0) hzero_norm hzero_err)
  refine ⟨Nat.floor_le hX0, ?_⟩
  intro w hR
  have hw_bound : ∀ k : Fin d, |(w k : ℝ)| ≤
      Real.sqrt ((1 / 5 : ℝ) * (9 / 4 : ℝ) ^ (d - 1 - k.val) + 4 / 5) *
        ((c * Real.sqrt (d : ℝ) * s) / r_min) :=
    fun k => abs_w_le_cauchy_schwarz r mu w hrmin hr hmu hR k
  have herr : ∀ k : Fin d,
      |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
        ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)| ≤ eps_mu := by
    intro k
    have h1 := mu_approx_row_error_le M P r mu w hrmin hr hmu hR (by positivity) hM k
    have hpow : (3 / 2 : ℝ) ^ (d - 1 - k.val) ≤ (3 / 2 : ℝ) ^ (d - 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have hR0 : 0 ≤ c * Real.sqrt (d : ℝ) * s := by positivity
    have hsqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
    calc |∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j),
            ((M j k : ℝ) / (2 : ℝ) ^ P - mu j k) * (w j : ℝ)|
        ≤ (1 / (2 : ℝ) ^ (P + 1)) * (2 / Real.sqrt 5) *
            (3 / 2 : ℝ) ^ (d - 1 - k.val) * ((c * Real.sqrt (d : ℝ) * s) / r_min) := h1
      _ ≤ (1 / (2 : ℝ) ^ (P + 1)) * (2 / Real.sqrt 5) *
            ((3 / 2 : ℝ) ^ (d - 1) * ((c * Real.sqrt (d : ℝ) * s) / r_min)) := by
          rw [mul_assoc ((1 / (2 : ℝ) ^ (P + 1)) * (2 / Real.sqrt 5))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow (div_nonneg hR0 (le_of_lt hrmin))) (by positivity)
      _ ≤ (1 / (2 : ℝ) ^ (P + 1)) * (2 / Real.sqrt 5) * (Real.sqrt 5 * (2 : ℝ) ^ P * eps_mu) :=
          mul_le_mul_of_nonneg_left hP_suff (by positivity)
      _ = eps_mu := by
          rw [pow_succ]
          field_simp [ne_of_gt hsqrt5_pos, ne_of_gt h2p_pos]
  have hlen_real := hball w hR herr
  have hlen_le : (encodeVec2M ps (babaiEncodeQOff M P (fun k => (ps k).offset P) w)).length ≤
      st.B := Nat.le_floor hlen_real
  have hisSome : (st.encode w).isSome := by
    rw [Babai2MParams.encode, encodePacked2M_isSome_iff]
    exact hlen_le
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hisSome
  exact ⟨hw_bound, p, hp, st.decodeFast_encode hp, st.decodeCanonical_encode hp⟩

end Submission.Babai
