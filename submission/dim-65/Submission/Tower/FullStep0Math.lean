import Submission.Tower.FullBridgeCommon

/-!
# Pure-Math `G ≤ 2^50` & `hlo_gap` Helpers for `FullStep0Bridge` (`FullStep0Math`)

Clean, zero-overlap pure-math helpers for the `#234`/`#235` `lo`-reset Step 0 design:
1. `step0_lllMathParams_G` — `LLLMathParams` for ANY `G_hi ∈ [1, 2^50]` (`G_sqrt = 2^25`,
   `G t := if t < lo then 1 else G_hi`, `M_sq = 65 * 2^66`, `S1 = 2^60`, `19`b headroom in `hP_unred`,
   `38`b headroom in `hS1_sr`).
2. `step0_siegel_ratio_le` — from `gsSqQ i ≤ (136/100) * gsSqQ (i + 1)` on `[a, b)`,
   proves `gsSqQ u ≤ (136/100)^(v - u) * gsSqQ v` for all `a ≤ u ≤ v < b`.
3. `step0_siegel_pow_28_le` / `step0_siegel_pow_65_le` — `(136/100)^28 ≤ 2^13`, `(136/100)^65 ≤ 2^29`.
4. `step0_gsSq_ge_of_block_min` — 3-line orthogonality proof: if `b_{lo-1}^*` is minimal in
   `π_{lo-1}(L[lo-1, hi))`, then every `B` with `SameRowLat B B_init` and rows `< lo, ≥ hi` fixed
   satisfies `(3 / 4) * gsSqQ B_init (lo - 1) ≤ gsSqQ B lo` (so `G = fun _ => 1` works verbatim!).
5. `step0_lovasz_swap_preserves_prefix_cap` — 3-line Lovász swap proof from `#235` that
   `fpLLLRange(0, m)` preserves `∀ t ≤ j, gsSqQ B t ≤ B_cap` across adjacent swaps.
6. `step0_bmax_bound_of_primal_step` — clean helper packaging `step0_lllMathParams_G` for any
   `G_hi ∈ [1, 2^50]`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open Submission.Step0

-- =====================================================================
-- Section 1: Concrete `LLLMathParams` for Step 0 with `G ≤ 2^50`
-- =====================================================================

private theorem fsm_hP_unred_50 :
    (7000 : ℚ) * (2 : ℚ) ^ 50 * (2 : ℚ) ^ 25 * (10 : ℚ) ^ 65 * (2 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 384 := by
  have h10 : (10 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 217 := by
    have h3 : (10 : ℚ) ^ 3 ≤ (2 : ℚ) ^ 10 := by norm_num
    have h21 : ((10 : ℚ) ^ 3) ^ 21 ≤ ((2 : ℚ) ^ 10) ^ 21 := pow_le_pow_left₀ (by positivity) h3 21
    have h2 : (10 : ℚ) ^ 2 ≤ (2 : ℚ) ^ 7 := by norm_num
    calc (10 : ℚ) ^ 65 = (10 : ℚ) ^ 63 * (10 : ℚ) ^ 2 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 210 * (2 : ℚ) ^ 7 :=
        mul_le_mul (by simpa only [← pow_mul] using h21) h2 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 217 := by rw [← pow_add]
  have h7000 : (7000 : ℚ) ≤ (2 : ℚ) ^ 13 := by norm_num
  calc (7000 : ℚ) * (2 : ℚ) ^ 50 * (2 : ℚ) ^ 25 * (10 : ℚ) ^ 65 * (2 : ℚ) ^ 65
      ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ 50 * (2 : ℚ) ^ 25 * (2 : ℚ) ^ 217 * (2 : ℚ) ^ 65 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul ?_ h10 (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right h7000 (by positivity)
    _ = (2 : ℚ) ^ 370 := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)

private theorem fsm_hS1_sr_50 :
    (3 : ℚ) * (48 / 25 : ℚ) ^ 65 * (2 : ℚ) ^ 25 * (2 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 190 := by
  have h65 : (48 / 25 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 65 :=
    pow_le_pow_left₀ (by positivity) (by norm_num : (48 / 25 : ℚ) ≤ 2) 65
  have h3 : (3 : ℚ) ≤ (2 : ℚ) ^ 2 := by norm_num
  calc (3 : ℚ) * (48 / 25 : ℚ) ^ 65 * (2 : ℚ) ^ 25 * (2 : ℚ) ^ 65
      ≤ (2 : ℚ) ^ 2 * (2 : ℚ) ^ 65 * (2 : ℚ) ^ 25 * (2 : ℚ) ^ 65 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul h3 h65 (by positivity) (by positivity)
    _ = (2 : ℚ) ^ 157 := by rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ (2 : ℚ) ^ 190 := pow_le_pow_right₀ (by norm_num) (by decide)

/-- Step-0 `G` profile for a single `fpLLLRange(lo, hi)` call: `1` below `lo`, `G_hi ∈ [1, 2^50]` from `lo` up. -/
def step0G (lo : Nat) (G_hi : ℚ) (t : Nat) : ℚ :=
  if t < lo then 1 else G_hi

/-- Concrete `LLLMathParams` for ANY Step-0 `fpLLLRange(lo, hi)` call with `G_hi ∈ [1, 2^50]`
(`G_sqrt = 2^25`, `M_sq = 65 * 2^66`, `S1 = 2^60`, `19`b headroom in `hP_unred`, `38`b in `hS1_sr`). -/
theorem step0_lllMathParams_G {k m lo hi : Nat} {B_init : Fin k → Fin k → Int}
    {L_lo_sq G_hi : ℚ}
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hlo_hi : lo ≤ hi) (hhi_m : hi ≤ m) (hm_k : m ≤ k)
    (hG_le : G_hi ≤ (2 : ℚ) ^ 50)
    (hL_min : 0 < lo → (hlohi : lo < hi) →
      ∀ B : Fin k → Fin k → Int, SameRowLat B B_init →
        (∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B ⟨r, hr⟩ = B_init ⟨r, hr⟩) →
        L_lo_sq ≤ gsSqQ B lo (by omega))
    (hL_gap : ∀ (hlo0 : 0 < lo) (hlohi : lo < hi),
      gsSqQ B_init (lo - 1) (by omega) ≤ (136 / 100 : ℚ) * L_lo_sq * G_hi) :
    LLLMathParams m lo hi 0 0 0 B_init
      ((65 : ℚ) * (2 : ℚ) ^ 66) ((2 : ℚ) ^ 65) ((2 : ℚ) ^ 25) L_lo_sq (step0G lo G_hi) := by
  have hGk : step0G lo G_hi k ≤ (2 : ℚ) ^ 50 := by
    unfold step0G; split_ifs
    · exact one_le_pow₀ (by norm_num)
    · exact hG_le
  refine {
    hk1 := hk1, hk65 := hk65, hlo_hi := hlo_hi, hhi_m := hhi_m, hm_k := hm_k
    hsh2 := by decide, htp := by decide, htp_lo := fun h => absurd rfl h
    hM_nn := by positivity
    hM_S1 := by simp only [pow_zero, div_one]; norm_num
    hM_190 := by norm_num
    hS1_ge := by norm_num
    hS1_le := by norm_num
    hGsq_ge := by norm_num
    hGsq_le := by norm_num
    hGsq_sq := by
      have hsq : ((2 : ℚ) ^ 25) ^ 2 = (2 : ℚ) ^ 50 := by rw [← pow_mul]
      rw [hsq]; exact hGk
    hG_const := fun a ha => by
      unfold step0G; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    hP_unred := by
      have h10 : (10 : ℚ) ^ k ≤ (10 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
      calc (7000 : ℚ) * step0G lo G_hi k * (2 : ℚ) ^ 25 * (10 : ℚ) ^ k * (2 : ℚ) ^ 65
          ≤ (7000 : ℚ) * (2 : ℚ) ^ 50 * (2 : ℚ) ^ 25 * (10 : ℚ) ^ 65 * (2 : ℚ) ^ 65 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul ?_ h10 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGk (by norm_num)) (by positivity)
        _ ≤ (2 : ℚ) ^ 384 := fsm_hP_unred_50
    hS1_sr := by
      have h1 : (48 / 25 : ℚ) ^ k ≤ (48 / 25 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
      calc (3 : ℚ) * (48 / 25 : ℚ) ^ k * (2 : ℚ) ^ 25 * (2 : ℚ) ^ 65
          ≤ (3 : ℚ) * (48 / 25 : ℚ) ^ 65 * (2 : ℚ) ^ 25 * (2 : ℚ) ^ 65 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
        _ ≤ (2 : ℚ) ^ 190 := fsm_hS1_sr_50
    hlo_gap := fun hlo0 hlohi =>
      ⟨hL_min hlo0 hlohi, by
        simp only [gsSqS_zero, pow_zero, div_one]
        unfold step0G
        rw [ite_eq_left (by omega : lo - 1 < lo), ite_eq_right (by omega : ¬lo < lo), mul_one]
        exact hL_gap hlo0 hlohi⟩
    hsh2_0 := fun _ => rfl
  }

-- =====================================================================
-- Section 2: Siegel Ratio Bounds & Prefix-Cap Preservation
-- =====================================================================

/-- Telescoping Siegel ratio: if `gsSqQ i ≤ (136/100) * gsSqQ (i + 1)` on `[a, b)`,
then `gsSqQ u ≤ (136/100)^(v - u) * gsSqQ v` for all `a ≤ u ≤ v < b`. -/
theorem step0_siegel_ratio_le {k a b : Nat} {B : Fin k → Fin k → Int}
    (hb : b ≤ k)
    (hs : ∀ i (hi : i + 1 < b), a ≤ i →
      gsSqQ B i (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (i + 1) (by omega))
    {u v : Nat} (hau : a ≤ u) (huv : u ≤ v) (hvb : v < b) :
    gsSqQ B u (by omega) ≤ (136 / 100 : ℚ) ^ (v - u) * gsSqQ B v (by omega) := by
  have hd : ∀ d (hd' : u + d < b),
      gsSqQ B u (by omega) ≤ (136 / 100 : ℚ) ^ d * gsSqQ B (u + d) (by omega) := by
    intro d
    induction d with
    | zero => intro _; simp only [Nat.add_zero, pow_zero, one_mul, le_rfl]
    | succ d ih =>
      intro hd'
      have h1 := ih (by omega)
      have h2 := hs (u + d) (by omega) (by omega)
      have h3 : (136 / 100 : ℚ) ^ d * gsSqQ B (u + d) (by omega) ≤
          (136 / 100 : ℚ) ^ d * ((136 / 100 : ℚ) * gsSqQ B (u + d + 1) (by omega)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have hq : gsSqQ B (u + d + 1) (by omega) = gsSqQ B (u + (d + 1)) (by omega) := by
        congr 1
      calc gsSqQ B u (by omega)
          ≤ (136 / 100 : ℚ) ^ d * ((136 / 100 : ℚ) * gsSqQ B (u + d + 1) (by omega)) := h1.trans h3
        _ = (136 / 100 : ℚ) ^ (d + 1) * gsSqQ B (u + (d + 1)) (by omega) := by
            rw [hq, pow_succ]; ring
  have h := hd (v - u) (by omega)
  have hq : gsSqQ B (u + (v - u)) (by omega) = gsSqQ B v (by omega) := by congr 1; omega
  rwa [hq] at h

theorem step0_siegel_pow_28_le : (136 / 100 : ℚ) ^ 28 ≤ (2 : ℚ) ^ 13 := by
  have hnat : 136 ^ 28 ≤ 2 ^ 13 * 100 ^ 28 := by decide
  have hq : (136 : ℚ) ^ 28 ≤ (2 : ℚ) ^ 13 * (100 : ℚ) ^ 28 := by exact_mod_cast hnat
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℚ) < (100 : ℚ) ^ 28)]
  exact hq

theorem step0_siegel_pow_65_le : (136 / 100 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 29 := by
  have hnat : 136 ^ 65 ≤ 2 ^ 29 * 100 ^ 65 := by decide
  have hq : (136 : ℚ) ^ 65 ≤ (2 : ℚ) ^ 29 * (100 : ℚ) ^ 65 := by exact_mod_cast hnat
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℚ) < (100 : ℚ) ^ 65)]
  exact hq

/-- 3-line orthogonality lower bound (`#235`):
if `b_{lo - 1}^*` has minimal squared norm among all nonzero vectors in `π_{lo - 1}(L[lo - 1, hi))`
that are linearly independent of `B_init[0..lo-2]`, then for EVERY `B` with `SameRowLat B B_init`
and rows `< lo, ≥ hi` fixed, `(3 / 4) * gsSqQ B_init (lo - 1) ≤ gsSqQ B lo`! -/
theorem step0_gsSq_ge_three_fourths_of_min {k lo hi : Nat} {B_init B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0)
    (hlo0 : 0 < lo) (hlohi : lo < hi) (hhik : hi ≤ k)
    (hfix : ∀ r (hr : r < k), r < lo → B ⟨r, hr⟩ = B_init ⟨r, hr⟩)
    (hmin : ∀ c : Int,
      let v : Fin k → ℚ := fun t =>
        bStar B lo (by omega) t + (gsMuQ B lo (lo - 1) (by omega) (by omega) + (c : ℚ)) * bStar B (lo - 1) (by omega) t
      gsSqQ B_init (lo - 1) (by omega) ≤ gsDot v v) :
    (3 / 4 : ℚ) * gsSqQ B_init (lo - 1) (by omega) ≤ gsSqQ B lo (by omega) := by
  have hbB := bStar_props B hdet
  set mu : ℚ := gsMuQ B lo (lo - 1) (by omega) (by omega)
  set c : Int := -round mu
  have hfrac : |mu + (c : ℚ)| ≤ 1 / 2 := by
    have hr := abs_sub_round mu
    dsimp only [c]; push_cast
    rw [show mu + -(round mu : ℚ) = mu - (round mu : ℚ) by ring]
    exact hr
  have hsq : (mu + (c : ℚ)) ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs (mu + (c : ℚ))]
    calc |mu + (c : ℚ)| ^ 2 ≤ (1 / 2 : ℚ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfrac 2
      _ = 1 / 4 := by norm_num
  have horth : gsDot (bStar B lo (by omega)) (bStar B (lo - 1) (by omega)) = 0 :=
    (hbB lo (by omega)).1 (lo - 1) (by omega)
  have horth' : gsDot (bStar B (lo - 1) (by omega)) (bStar B lo (by omega)) = 0 := by
    unfold gsDot; rw [Finset.sum_congr rfl fun t _ => mul_comm _ _]; exact horth
  have hbeq : bStar B (lo - 1) (by omega) = bStar B_init (lo - 1) (by omega) := by
    have hall : ∀ t (ht : t < lo), bStar B t (by omega) = bStar B_init t (by omega) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t iht =>
        intro ht; funext col
        conv_lhs => rw [bStar]
        conv_rhs => rw [bStar]
        dsimp only
        rw [congrFun (hfix t (by omega) ht) col]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        have hrt : (fun r => (B ⟨t, by omega⟩ r : ℚ)) = fun r => (B_init ⟨t, by omega⟩ r : ℚ) := by
          funext r; rw [congrFun (hfix t (by omega) ht) r]
        rw [iht u.val u.isLt (by omega), hrt]
    exact hall (lo - 1) (by omega)
  have hgs_eq : gsSqQ B (lo - 1) (by omega) = gsSqQ B_init (lo - 1) (by omega) := by
    unfold gsSqQ; rw [hbeq]
  have hdot : gsDot
      (fun t => bStar B lo (by omega) t + (mu + (c : ℚ)) * bStar B (lo - 1) (by omega) t)
      (fun t => bStar B lo (by omega) t + (mu + (c : ℚ)) * bStar B (lo - 1) (by omega) t) =
      gsSqQ B lo (by omega) + (mu + (c : ℚ)) ^ 2 * gsSqQ B_init (lo - 1) (by omega) := by
    rw [← hgs_eq]
    unfold gsSqQ gsDot at *
    have hsum : ∀ t : Fin k,
        (bStar B lo (by omega) t + (mu + (c : ℚ)) * bStar B (lo - 1) (by omega) t) *
        (bStar B lo (by omega) t + (mu + (c : ℚ)) * bStar B (lo - 1) (by omega) t) =
        bStar B lo (by omega) t * bStar B lo (by omega) t +
        (mu + (c : ℚ)) * (bStar B lo (by omega) t * bStar B (lo - 1) (by omega) t) +
        (mu + (c : ℚ)) * (bStar B (lo - 1) (by omega) t * bStar B lo (by omega) t) +
        (mu + (c : ℚ)) ^ 2 * (bStar B (lo - 1) (by omega) t * bStar B (lo - 1) (by omega) t) := fun t => by ring
    simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [horth, horth']; ring
  have hmin' := hmin c
  dsimp only at hmin'
  rw [hdot] at hmin'
  have hgs_nn : 0 ≤ gsSqQ B_init (lo - 1) (by omega) := by
    rw [← hgs_eq]; exact (hbB (lo - 1) (by omega)).2.1.le
  have hmul : (mu + (c : ℚ)) ^ 2 * gsSqQ B_init (lo - 1) (by omega) ≤
      (1 / 4 : ℚ) * gsSqQ B_init (lo - 1) (by omega) :=
    mul_le_mul_of_nonneg_right hsq hgs_nn
  linarith only [hmin', hmul]

/-- Exact `gsSqQ` preservation for rows strictly before a swap (`t < i - 1`). -/
theorem step0_gsSqQ_rowSwap_lt_eq {k i t : Nat} {B : Fin k → Fin k → Int}
    (hi : 1 ≤ i) (hik : i < k) (ht : t < i - 1) :
    gsSqQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) t (by omega) = gsSqQ B t (by omega) := by
  have hrows : ∀ r (_hr : r < t + 1),
      rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩ ⟨r, by omega⟩ = B ⟨r, by omega⟩ := fun r _hr => by
    funext col
    unfold rowSwap
    rw [Equiv.swap_apply_of_ne_of_ne
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  have hb : ∀ u (_hu : u ≤ t),
      bStar (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) u (by omega) = bStar B u (by omega) := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ihu =>
      intro _hu; funext col
      conv_lhs => rw [bStar]
      conv_rhs => rw [bStar]
      dsimp only
      rw [congrFun (hrows u (by omega)) col]
      congr 1; refine Finset.sum_congr rfl fun v _ => ?_
      have hrt : (fun r => (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩ ⟨u, by omega⟩ r : ℚ)) =
          fun r => (B ⟨u, by omega⟩ r : ℚ) := by
        funext r; rw [congrFun (hrows u (by omega)) r]
      rw [ihu v.val v.isLt (by omega), hrt]
  unfold gsSqQ; rw [hb t le_rfl]

-- =====================================================================
-- Section 3: 6-Line Cauchy-Schwarz Lower Bounds for `hlo_gap`
-- =====================================================================

theorem gsDot_cauchy_schwarz {k : Nat} (u v : Fin k → ℚ) :
    (gsDot u v) ^ 2 ≤ gsDot u u * gsDot v v := by
  by_cases hv : gsDot v v = 0
  · have hzero : ∀ i : Fin k, v i = 0 := fun i => by
      have hsum : ∑ j : Fin k, v j * v j = 0 := hv
      have hmem : v i * v i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp hsum i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hmem
    have hduv : gsDot u v = 0 := by unfold gsDot; simp only [hzero, mul_zero, Finset.sum_const_zero]
    rw [hduv, hv]; norm_num
  · have hv_pos : 0 < gsDot v v := by
      refine lt_of_le_of_ne ?_ (Ne.symm hv)
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    set t : ℚ := -gsDot u v / gsDot v v
    have hnn : 0 ≤ gsDot (fun i => u i + t * v i) (fun i => u i + t * v i) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hexp : gsDot (fun i => u i + t * v i) (fun i => u i + t * v i) =
        gsDot u u + 2 * t * gsDot u v + t ^ 2 * gsDot v v := by
      unfold gsDot
      have h : ∀ i : Fin k, (u i + t * v i) * (u i + t * v i) =
          u i * u i + (2 * t) * (u i * v i) + t ^ 2 * (v i * v i) := fun i => by ring
      simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp] at hnn
    have hcalc : gsDot u u + 2 * t * gsDot u v + t ^ 2 * gsDot v v =
        (gsDot u u * gsDot v v - (gsDot u v) ^ 2) / gsDot v v := by
      dsimp only [t]; field_simp; ring
    rw [hcalc, div_nonneg_iff] at hnn
    rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith only [h1]
    · linarith only [hv_pos, h2]

private theorem bStar_eq_row_sub_sum {k j : Nat} {B : Fin k → Fin k → Int} (hj : j < k) (c : Fin k) :
    bStar B j hj c =
      (B ⟨j, hj⟩ c : ℚ) - ∑ u : Fin j, gsMuQ B j u.val hj (by omega) * bStar B u.val (by omega) c := by
  conv_lhs => rw [bStar]
  rfl

private theorem row_eq_bStar_add_sum {k j : Nat} {B : Fin k → Fin k → Int} (hj : j < k) (c : Fin k) :
    (B ⟨j, hj⟩ c : ℚ) =
      bStar B j hj c + ∑ u : Fin j, gsMuQ B j u.val hj (by omega) * bStar B u.val (by omega) c := by
  have h := bStar_eq_row_sub_sum (B := B) hj c
  linarith only [h]

private theorem gsDot_row_bStar_eq_zero_of_lt {k t r : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (htr : t < r) (hrk : r < k) :
    gsDot (fun c => (B ⟨t, by omega⟩ c : ℚ)) (bStar B r hrk) = 0 := by
  have hb := bStar_props B hdet
  unfold gsDot
  simp_rw [row_eq_bStar_add_sum (B := B) (by omega : t < k), add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∑ c : Fin k, bStar B t (by omega) c * bStar B r hrk c = 0 := by
    rw [Finset.sum_congr rfl fun c _ => mul_comm _ _]
    exact (hb r hrk).1 t htr
  have hsum0 : ∑ x : Fin t, ∑ y : Fin k,
      gsMuQ B t x.val (by omega) (by omega) * bStar B x.val (by omega) y * bStar B r hrk y = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 := (hb r hrk).1 x.val (by omega)
    unfold gsDot at h0
    have heq : ∑ y : Fin k, gsMuQ B t x.val (by omega) (by omega) * bStar B x.val (by omega) y * bStar B r hrk y =
        gsMuQ B t x.val (by omega) (by omega) * ∑ y : Fin k, bStar B r hrk y * bStar B x.val (by omega) y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [heq, h0, mul_zero]
  rw [h1, hsum0, add_zero]

private theorem gsDot_row_bStar_self {k r : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hrk : r < k) :
    gsDot (fun c => (B ⟨r, hrk⟩ c : ℚ)) (bStar B r hrk) = gsSqQ B r hrk := by
  have hb := bStar_props B hdet
  unfold gsDot gsSqQ
  simp_rw [row_eq_bStar_add_sum (B := B) hrk, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : ∑ x : Fin r, ∑ y : Fin k,
      gsMuQ B r x.val hrk (by omega) * bStar B x.val (by omega) y * bStar B r hrk y = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 := (hb r hrk).1 x.val x.isLt
    unfold gsDot at h0
    have heq : ∑ y : Fin k, gsMuQ B r x.val hrk (by omega) * bStar B x.val (by omega) y * bStar B r hrk y =
        gsMuQ B r x.val hrk (by omega) * ∑ y : Fin k, bStar B r hrk y * bStar B x.val (by omega) y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [heq, h0, mul_zero]
  rw [h2, add_zero]; rfl

private theorem bStar_eq_of_prefix_eq {k lo : Nat} (hlok : lo ≤ k) {B1 B2 : Fin k → Fin k → Int}
    (hfix : ∀ r (hr : r < k), r < lo → B1 ⟨r, hr⟩ = B2 ⟨r, hr⟩) :
    ∀ t (ht : t < lo), bStar B1 t (by omega) = bStar B2 t (by omega) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t iht =>
    intro ht; funext col
    conv_lhs => rw [bStar]
    conv_rhs => rw [bStar]
    dsimp only
    rw [congrFun (hfix t (by omega) ht) col]
    congr 1; refine Finset.sum_congr rfl fun u _ => ?_
    have hrt : (fun r => (B1 ⟨t, by omega⟩ r : ℚ)) = fun r => (B2 ⟨t, by omega⟩ r : ℚ) := by
      funext r; rw [congrFun (hfix t (by omega) ht) r]
    rw [iht u.val u.isLt (by omega), hrt]

/-- **6-Line Cauchy-Schwarz Block Lower Bound:**
If `B[lo] = ∑_{t < hi} x_t B_init[t]` with `B` matching `B_init` on `[0, lo)`, and `det B ≠ 0`,
`det B_init ≠ 0`, then there exists `r ∈ [lo, hi)` with `gsSqQ B_init r ≤ gsSqQ B lo`. -/
theorem step0_gsSq_ge_min_of_span {k lo hi : Nat} {B_init B : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B_init).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (hlohi : lo < hi) (hhik : hi ≤ k)
    (hfix : ∀ r (hr : r < k), r < lo → B ⟨r, hr⟩ = B_init ⟨r, hr⟩)
    (x : Fin k → Int)
    (hspan : ∀ c : Fin k, B ⟨lo, by omega⟩ c = ∑ t : Fin k, x t * B_init t c)
    (hzero : ∀ t : Fin k, hi ≤ t.val → x t = 0) :
    ∃ r, ∃ _hr : r < hi, lo ≤ r ∧ gsSqQ B_init r (by omega) ≤ gsSqQ B lo (by omega) := by
  have hb0 := bStar_props B_init hdet0
  have hb := bStar_props B hdet
  have hbeq := bStar_eq_of_prefix_eq (by omega : lo ≤ k) hfix
  let S : Finset (Fin k) := Finset.univ.filter fun t => lo ≤ t.val ∧ t.val < hi ∧ x t ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ t : Fin k, lo ≤ t.val → x t = 0 := fun t ht => by
      by_cases hthi : t.val < hi
      · by_contra hne
        have : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht, hthi, hne⟩
        rw [hemp] at this; exact Finset.notMem_empty t this
      · exact hzero t (by omega)
    have hdot0 : gsSqQ B lo (by omega) = 0 := by
      have hself : gsDot (fun c => (B ⟨lo, by omega⟩ c : ℚ)) (bStar B lo (by omega)) =
          gsSqQ B lo (by omega) := gsDot_row_bStar_self hdet (by omega)
      rw [← hself]; unfold gsDot
      have hrep : ∀ c : Fin k, (B ⟨lo, by omega⟩ c : ℚ) = ∑ t : Fin k, (x t : ℚ) * (B_init t c : ℚ) := fun c => by
        rw [hspan c]; push_cast; rfl
      simp_rw [hrep, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases htl : t.val < lo
      · have hft : (fun c => (B_init t c : ℚ)) = fun c => (B t c : ℚ) := by
          funext c; rw [congrFun (hfix t.val t.isLt htl) c]
        have heq : ∑ c : Fin k, (x t : ℚ) * (B_init t c : ℚ) * bStar B lo (by omega) c =
            (x t : ℚ) * gsDot (fun c => (B ⟨t.val, t.isLt⟩ c : ℚ)) (bStar B lo (by omega)) := by
          unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
          have := congrFun hft c; rw [this]; ring
        rw [heq, gsDot_row_bStar_eq_zero_of_lt hdet htl (by omega), mul_zero]
      · rw [hall t (by omega)]; simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero]
    linarith only [(hb lo (by omega)).2.1, hdot0]
  let rfin : Fin k := S.max' hS_ne
  have hr_mem : rfin ∈ S := Finset.max'_mem S hS_ne
  have ⟨hlo_r, hr_hi, hxr_ne⟩ := (Finset.mem_filter.mp hr_mem).2
  have hdot_eq : gsDot (bStar B lo (by omega)) (bStar B_init rfin.val rfin.isLt) =
      (x rfin : ℚ) * gsSqQ B_init rfin.val rfin.isLt := by
    have hlo_sub : ∀ c : Fin k, bStar B lo (by omega) c =
        (B ⟨lo, by omega⟩ c : ℚ) -
          ∑ u : Fin lo, gsMuQ B lo u.val (by omega) (by omega) * bStar B_init u.val (by omega) c := fun c => by
      rw [bStar_eq_row_sub_sum (B := B) (by omega : lo < k) c]
      congr 1; refine Finset.sum_congr rfl fun u _ => by rw [hbeq u.val u.isLt]
    have hsub0 : gsDot (fun c => ∑ u : Fin lo, gsMuQ B lo u.val (by omega) (by omega) * bStar B_init u.val (by omega) c)
        (bStar B_init rfin.val rfin.isLt) = 0 := by
      unfold gsDot; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      have h0 := (hb0 rfin.val rfin.isLt).1 u.val (by omega)
      unfold gsDot at h0
      have heq : ∑ c : Fin k, gsMuQ B lo u.val (by omega) (by omega) * bStar B_init u.val (by omega) c *
            bStar B_init rfin.val rfin.isLt c =
          gsMuQ B lo u.val (by omega) (by omega) * ∑ c : Fin k, bStar B_init rfin.val rfin.isLt c *
            bStar B_init u.val (by omega) c := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [heq, h0, mul_zero]
    have hbrow : gsDot (fun c => (B ⟨lo, by omega⟩ c : ℚ)) (bStar B_init rfin.val rfin.isLt) =
        (x rfin : ℚ) * gsSqQ B_init rfin.val rfin.isLt := by
      unfold gsDot
      have hrep : ∀ c : Fin k, (B ⟨lo, by omega⟩ c : ℚ) = ∑ t : Fin k, (x t : ℚ) * (B_init t c : ℚ) := fun c => by
        rw [hspan c]; push_cast; rfl
      simp_rw [hrep, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [Finset.sum_eq_single rfin]
      · have heq : ∑ c : Fin k, (x rfin : ℚ) * (B_init rfin c : ℚ) * bStar B_init rfin.val rfin.isLt c =
            (x rfin : ℚ) * gsDot (fun c => (B_init ⟨rfin.val, rfin.isLt⟩ c : ℚ)) (bStar B_init rfin.val rfin.isLt) := by
          unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        rw [heq, gsDot_row_bStar_self hdet0 rfin.isLt]
      · intro t _ htne
        by_cases htl : t.val < rfin.val
        · have heq : ∑ c : Fin k, (x t : ℚ) * (B_init t c : ℚ) * bStar B_init rfin.val rfin.isLt c =
              (x t : ℚ) * gsDot (fun c => (B_init ⟨t.val, t.isLt⟩ c : ℚ)) (bStar B_init rfin.val rfin.isLt) := by
            unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          rw [heq, gsDot_row_bStar_eq_zero_of_lt hdet0 htl rfin.isLt, mul_zero]
        · have ht_gt : rfin.val < t.val := by
            have : t.val ≠ rfin.val := fun h => htne (Fin.ext h)
            omega
          have hx0 : x t = 0 := by
            by_cases hthi : t.val < hi
            · by_contra hne
              have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega, hthi, hne⟩
              have hle : t.val ≤ rfin.val := Finset.le_max' S t htS
              omega
            · exact hzero t (by omega)
          rw [hx0]; simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero]
      · intro h; exact absurd (Finset.mem_univ rfin) h
    have hsplit : gsDot (bStar B lo (by omega)) (bStar B_init rfin.val rfin.isLt) =
        gsDot (fun c => (B ⟨lo, by omega⟩ c : ℚ)) (bStar B_init rfin.val rfin.isLt) -
        gsDot (fun c => ∑ u : Fin lo, gsMuQ B lo u.val (by omega) (by omega) * bStar B_init u.val (by omega) c)
          (bStar B_init rfin.val rfin.isLt) := by
      unfold gsDot; simp_rw [hlo_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hbrow, hsub0, sub_zero]
  have hcs := gsDot_cauchy_schwarz (bStar B lo (by omega)) (bStar B_init rfin.val rfin.isLt)
  rw [hdot_eq] at hcs
  change ((x rfin : ℚ) * gsSqQ B_init rfin.val rfin.isLt) ^ 2 ≤
      gsSqQ B lo (by omega) * gsSqQ B_init rfin.val rfin.isLt at hcs
  have hpos := (hb0 rfin.val rfin.isLt).2.1
  have hxr_sq : (1 : ℚ) ≤ (x rfin : ℚ) ^ 2 := by
    have : (1 : Int) ≤ x rfin ^ 2 := by
      have habs : (1 : Int) ≤ |x rfin| := Int.one_le_abs hxr_ne
      nlinarith only [habs, sq_abs (x rfin)]
    exact_mod_cast this
  have hcancel : (x rfin : ℚ) ^ 2 * gsSqQ B_init rfin.val rfin.isLt ≤ gsSqQ B lo (by omega) := by
    nlinarith only [hcs, hpos]
  exact ⟨rfin.val, hr_hi, hlo_r, le_trans (by nlinarith only [hxr_sq, hpos]) hcancel⟩

/-- Corollary combining `step0_gsSq_ge_min_of_span` with `step0_siegel_ratio_le`:
if `B_init` is exact Siegel-reduced on `[lo - 1, hi)`, then `gsSqQ B lo ≥ (136/100)^(-(hi - lo)) * gsSqQ B_init (lo - 1)`. -/
theorem step0_gsSq_ge_of_siegel_span {k lo hi : Nat} {B_init B : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B_init).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (hlo0 : 0 < lo) (hlohi : lo < hi) (hhik : hi ≤ k)
    (hs : ∀ i (hi' : i + 1 < hi), lo - 1 ≤ i →
      gsSqQ B_init i (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_init (i + 1) (by omega))
    (hfix : ∀ r (hr : r < k), r < lo → B ⟨r, hr⟩ = B_init ⟨r, hr⟩)
    (x : Fin k → Int)
    (hspan : ∀ c : Fin k, B ⟨lo, by omega⟩ c = ∑ t : Fin k, x t * B_init t c)
    (hzero : ∀ t : Fin k, hi ≤ t.val → x t = 0) :
    gsSqQ B_init (lo - 1) (by omega) ≤
      (136 / 100 : ℚ) ^ (hi - lo) * gsSqQ B lo (by omega) := by
  obtain ⟨r, hr_hi, hlo_r, hge⟩ :=
    step0_gsSq_ge_min_of_span hdet0 hdet hlohi hhik hfix x hspan hzero
  have hrat := step0_siegel_ratio_le hhik hs (u := lo - 1) (v := r) le_rfl (by omega) hr_hi
  have hpow : (136 / 100 : ℚ) ^ (r - (lo - 1)) ≤ (136 / 100 : ℚ) ^ (hi - lo) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : 0 ≤ gsSqQ B_init r (by omega) := (bStar_props B_init hdet0 r (by omega)).2.1.le
  calc gsSqQ B_init (lo - 1) (by omega)
      ≤ (136 / 100 : ℚ) ^ (r - (lo - 1)) * gsSqQ B_init r (by omega) := hrat
    _ ≤ (136 / 100 : ℚ) ^ (hi - lo) * gsSqQ B_init r (by omega) := mul_le_mul_of_nonneg_right hpow hpos
    _ ≤ (136 / 100 : ℚ) ^ (hi - lo) * gsSqQ B lo (by omega) := mul_le_mul_of_nonneg_left hge (by positivity)

/-- `Case A / Case B` lower bound for `fpS8Dual28` (`t = 1..11`):
given `B_before` Siegel-reduced on `[lo - 1, hi)` matching `B_init` on `[mid, hi)` with
`gsSqQ B_init (lo - 1) ≤ gsSqQ B_before (lo - 1)`, and `b_{lo - 1}^*` minimal in `π_{lo - 1}(L[lo - 1, mid))`:
for ANY `B` matching `B_init` on `[0, lo)` with `B[lo] = ∑_{t < hi} x_t B_init[t]`,
either `gsSqQ B lo ≥ (3/4) * gsSqQ B_init (lo - 1)` or `gsSqQ B lo ≥ (136/100)^(-(hi - lo)) * gsSqQ B_init (lo - 1)`. -/
theorem step0_gsSq_ge_min_or_siegel {k lo mid hi : Nat} {B_before B_init B : Fin k → Fin k → Int}
    (hdetB : (Matrix.of B_before).det ≠ 0) (hdet0 : (Matrix.of B_init).det ≠ 0)
    (hdet : (Matrix.of B).det ≠ 0)
    (hlo0 : 0 < lo) (hlom : lo < mid) (hmhi : mid ≤ hi) (hhik : hi ≤ k)
    (hfix_mid : ∀ r (hr : r < k), mid ≤ r → r < hi → B_init ⟨r, hr⟩ = B_before ⟨r, hr⟩)
    (hspan_mid : ∀ t : Fin k, t.val < mid → ∃ y : Fin k → Int,
      (∀ u : Fin k, mid ≤ u.val → y u = 0) ∧
      ∀ c : Fin k, B_init t c = ∑ u : Fin k, y u * B_before u c)
    (hs : ∀ i (hi' : i + 1 < hi), lo - 1 ≤ i →
      gsSqQ B_before i (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B_before (i + 1) (by omega))
    (hle_prev : gsSqQ B_init (lo - 1) (by omega) ≤ gsSqQ B_before (lo - 1) (by omega))
    (hfix : ∀ r (hr : r < k), r < lo → B ⟨r, hr⟩ = B_init ⟨r, hr⟩)
    (hmin : ∀ w : Fin k → Int, (∀ t : Fin k, mid ≤ t.val → w t = 0) →
      (∃ t : Fin k, lo - 1 ≤ t.val ∧ t.val < mid ∧ w t ≠ 0) →
      let v : Fin k → ℚ := fun c => ∑ t : Fin k, (w t : ℚ) * (B_init t c : ℚ)
      gsSqQ B_init (lo - 1) (by omega) ≤
        gsDot v v - ∑ u : Fin (lo - 1), (gsDot v (bStar B_init u.val (by omega))) ^ 2 / gsSqQ B_init u.val (by omega))
    (x : Fin k → Int)
    (hspan : ∀ c : Fin k, B ⟨lo, by omega⟩ c = ∑ t : Fin k, x t * B_init t c)
    (hzero : ∀ t : Fin k, hi ≤ t.val → x t = 0) :
    gsSqQ B_init (lo - 1) (by omega) ≤
      (136 / 100 : ℚ) ^ (hi - lo) * gsSqQ B lo (by omega) := by
  by_cases hhi_nz : ∃ t : Fin k, mid ≤ t.val ∧ t.val < hi ∧ x t ≠ 0
  · -- Case B: some coordinate in `[mid, hi)` is nonzero; project onto max such `r` in `B_before`!
    let S : Finset (Fin k) := Finset.univ.filter fun t => mid ≤ t.val ∧ t.val < hi ∧ x t ≠ 0
    have hS_ne : S.Nonempty := by
      rcases hhi_nz with ⟨t, h1, h2, h3⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1, h2, h3⟩⟩
    let rfin : Fin k := S.max' hS_ne
    have ⟨hmid_r, hr_hi, hxr_ne⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have hbB := bStar_props B_before hdetB
    have hdot_eq : gsDot (bStar B lo (by omega)) (bStar B_before rfin.val rfin.isLt) =
        (x rfin : ℚ) * gsSqQ B_before rfin.val rfin.isLt := by
      have hsub_span : ∀ t : Fin k, t.val < mid →
          gsDot (fun c => (B_init t c : ℚ)) (bStar B_before rfin.val rfin.isLt) = 0 := fun t ht => by
        obtain ⟨y, hy0, hy⟩ := hspan_mid t ht
        unfold gsDot
        have hrep : ∀ c : Fin k, (B_init t c : ℚ) = ∑ u : Fin k, (y u : ℚ) * (B_before u c : ℚ) := fun c => by
          rw [hy c]; push_cast; rfl
        simp_rw [hrep, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u.val < mid
        · have heq : ∑ c : Fin k, (y u : ℚ) * (B_before u c : ℚ) * bStar B_before rfin.val rfin.isLt c =
              (y u : ℚ) * gsDot (fun c => (B_before ⟨u.val, u.isLt⟩ c : ℚ)) (bStar B_before rfin.val rfin.isLt) := by
            unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          rw [heq, gsDot_row_bStar_eq_zero_of_lt hdetB (by omega) rfin.isLt, mul_zero]
        · rw [hy0 u (by omega)]; simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero]
      have hlo_sub : ∀ c : Fin k, bStar B lo (by omega) c =
          (B ⟨lo, by omega⟩ c : ℚ) -
            ∑ u : Fin lo, gsMuQ B lo u.val (by omega) (by omega) * bStar B u.val (by omega) c := fun c =>
        bStar_eq_row_sub_sum (B := B) (by omega : lo < k) c
      have hb_orth : ∀ u (_hu : u < lo), gsDot (bStar B u (by omega)) (bStar B_before rfin.val rfin.isLt) = 0 := by
        intro u
        induction u using Nat.strong_induction_on with
        | ind u ihu =>
          intro _hu
          have hrep : ∀ c : Fin k, bStar B u (by omega) c =
              (B_init ⟨u, by omega⟩ c : ℚ) -
                ∑ v : Fin u, gsMuQ B u v.val (by omega) (by omega) * bStar B v.val (by omega) c := fun c => by
            rw [bStar_eq_row_sub_sum (B := B) (by omega : u < k) c, congrFun (hfix u (by omega) _hu) c]
          unfold gsDot; simp_rw [hrep, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]; rw [Finset.sum_comm]
          have h1 : ∑ c : Fin k, (B_init ⟨u, by omega⟩ c : ℚ) * bStar B_before rfin.val rfin.isLt c = 0 :=
            hsub_span ⟨u, by omega⟩ (by dsimp; omega)
          have h2 : ∑ v : Fin u, ∑ c : Fin k, gsMuQ B u v.val (by omega) (by omega) *
              bStar B v.val (by omega) c * bStar B_before rfin.val rfin.isLt c = 0 := by
            refine Finset.sum_eq_zero fun v _ => ?_
            have heq : ∑ c : Fin k, gsMuQ B u v.val (by omega) (by omega) * bStar B v.val (by omega) c *
                  bStar B_before rfin.val rfin.isLt c =
                gsMuQ B u v.val (by omega) (by omega) * gsDot (bStar B v.val (by omega)) (bStar B_before rfin.val rfin.isLt) := by
              unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
            rw [heq, ihu v.val v.isLt (by omega), mul_zero]
          rw [h1, h2, sub_self]
      have hsub0 : gsDot (fun c => ∑ u : Fin lo, gsMuQ B lo u.val (by omega) (by omega) * bStar B u.val (by omega) c)
          (bStar B_before rfin.val rfin.isLt) = 0 := by
        unfold gsDot; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun u _ => ?_
        have heq : ∑ c : Fin k, gsMuQ B lo u.val (by omega) (by omega) * bStar B u.val (by omega) c *
              bStar B_before rfin.val rfin.isLt c =
            gsMuQ B lo u.val (by omega) (by omega) * gsDot (bStar B u.val (by omega)) (bStar B_before rfin.val rfin.isLt) := by
          unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        rw [heq, hb_orth u.val u.isLt, mul_zero]
      have hbrow : gsDot (fun c => (B ⟨lo, by omega⟩ c : ℚ)) (bStar B_before rfin.val rfin.isLt) =
          (x rfin : ℚ) * gsSqQ B_before rfin.val rfin.isLt := by
        unfold gsDot
        have hrep : ∀ c : Fin k, (B ⟨lo, by omega⟩ c : ℚ) = ∑ t : Fin k, (x t : ℚ) * (B_init t c : ℚ) := fun c => by
          rw [hspan c]; push_cast; rfl
        simp_rw [hrep, Finset.sum_mul]; rw [Finset.sum_comm]
        rw [Finset.sum_eq_single rfin]
        · have heq : ∑ c : Fin k, (x rfin : ℚ) * (B_init rfin c : ℚ) * bStar B_before rfin.val rfin.isLt c =
              (x rfin : ℚ) * gsDot (fun c => (B_before ⟨rfin.val, rfin.isLt⟩ c : ℚ)) (bStar B_before rfin.val rfin.isLt) := by
            unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by
              rw [congrFun (hfix_mid rfin.val rfin.isLt hmid_r hr_hi) c]; ring
          rw [heq, gsDot_row_bStar_self hdetB rfin.isLt]
        · intro t _ htne
          by_cases htm : t.val < mid
          · have heq : ∑ c : Fin k, (x t : ℚ) * (B_init t c : ℚ) * bStar B_before rfin.val rfin.isLt c =
                (x t : ℚ) * gsDot (fun c => (B_init t c : ℚ)) (bStar B_before rfin.val rfin.isLt) := by
              unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
            rw [heq, hsub_span t htm, mul_zero]
          · by_cases htl : t.val < rfin.val
            · have heq : ∑ c : Fin k, (x t : ℚ) * (B_init t c : ℚ) * bStar B_before rfin.val rfin.isLt c =
                  (x t : ℚ) * gsDot (fun c => (B_before ⟨t.val, t.isLt⟩ c : ℚ)) (bStar B_before rfin.val rfin.isLt) := by
                unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by
                  rw [congrFun (hfix_mid t.val t.isLt (by omega) (by omega)) c]; ring
              rw [heq, gsDot_row_bStar_eq_zero_of_lt hdetB htl rfin.isLt, mul_zero]
            · have hx0 : x t = 0 := by
                by_cases hthi : t.val < hi
                · by_contra hne
                  have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega, hthi, hne⟩
                  have hle : t.val ≤ rfin.val := Finset.le_max' S t htS
                  have : t.val ≠ rfin.val := fun h => htne (Fin.ext h)
                  omega
                · exact hzero t (by omega)
              rw [hx0]; simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero]
        · intro h; exact absurd (Finset.mem_univ rfin) h
      have hsplit : gsDot (bStar B lo (by omega)) (bStar B_before rfin.val rfin.isLt) =
          gsDot (fun c => (B ⟨lo, by omega⟩ c : ℚ)) (bStar B_before rfin.val rfin.isLt) -
          gsDot (fun c => ∑ u : Fin lo, gsMuQ B lo u.val (by omega) (by omega) * bStar B u.val (by omega) c)
            (bStar B_before rfin.val rfin.isLt) := by
        unfold gsDot; simp_rw [hlo_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hsplit, hbrow, hsub0, sub_zero]
    have hcs := gsDot_cauchy_schwarz (bStar B lo (by omega)) (bStar B_before rfin.val rfin.isLt)
    rw [hdot_eq] at hcs
    change ((x rfin : ℚ) * gsSqQ B_before rfin.val rfin.isLt) ^ 2 ≤
        gsSqQ B lo (by omega) * gsSqQ B_before rfin.val rfin.isLt at hcs
    have hpos := (hbB rfin.val rfin.isLt).2.1
    have hxr_sq : (1 : ℚ) ≤ (x rfin : ℚ) ^ 2 := by
      have : (1 : Int) ≤ x rfin ^ 2 := by
        have habs : (1 : Int) ≤ |x rfin| := Int.one_le_abs hxr_ne
        nlinarith only [habs, sq_abs (x rfin)]
      exact_mod_cast this
    have hge : gsSqQ B_before rfin.val rfin.isLt ≤ gsSqQ B lo (by omega) := by
      have hcancel : (x rfin : ℚ) ^ 2 * gsSqQ B_before rfin.val rfin.isLt ≤ gsSqQ B lo (by omega) := by
        have h' : ((x rfin : ℚ) ^ 2 * gsSqQ B_before rfin.val rfin.isLt) * gsSqQ B_before rfin.val rfin.isLt ≤
            gsSqQ B lo (by omega) * gsSqQ B_before rfin.val rfin.isLt := by linarith only [hcs]
        exact le_of_mul_le_mul_right h' hpos
      exact (le_mul_of_one_le_left hpos.le hxr_sq).trans hcancel
    have hrat := step0_siegel_ratio_le hhik hs (u := lo - 1) (v := rfin.val) le_rfl (by omega) hr_hi
    have hpow : (136 / 100 : ℚ) ^ (rfin.val - (lo - 1)) ≤ (136 / 100 : ℚ) ^ (hi - lo) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc gsSqQ B_init (lo - 1) (by omega)
        ≤ gsSqQ B_before (lo - 1) (by omega) := hle_prev
      _ ≤ (136 / 100 : ℚ) ^ (rfin.val - (lo - 1)) * gsSqQ B_before rfin.val rfin.isLt := hrat
      _ ≤ (136 / 100 : ℚ) ^ (hi - lo) * gsSqQ B_before rfin.val rfin.isLt := mul_le_mul_of_nonneg_right hpow hpos.le
      _ ≤ (136 / 100 : ℚ) ^ (hi - lo) * gsSqQ B lo (by omega) := mul_le_mul_of_nonneg_left hge (by positivity)
  · -- Case A: `x t = 0` for all `t ≥ mid`, so `B[lo] ∈ L[0, mid)`!
    push Not at hhi_nz
    have hzero_mid : ∀ t : Fin k, mid ≤ t.val → x t = 0 := fun t ht =>
      if hthi : t.val < hi then hhi_nz t ht hthi else hzero t (by omega)
    have h34 : (3 / 4 : ℚ) * gsSqQ B_init (lo - 1) (by omega) ≤ gsSqQ B lo (by omega) := by
      apply step0_gsSq_ge_three_fourths_of_min hdet hlo0 hlom (by omega) hfix
      intro c
      set mu : ℚ := gsMuQ B lo (lo - 1) (by omega) (by omega)
      let w : Fin k → Int := fun t => if t.val = lo - 1 then x t + c else x t
      have hw_zero : ∀ t : Fin k, mid ≤ t.val → w t = 0 := fun t ht => by
        dsimp only [w]; rw [ite_eq_right (by omega)]; exact hzero_mid t ht
      have hnz : ∃ t : Fin k, lo ≤ t.val ∧ t.val < mid ∧ x t ≠ 0 := by
        by_contra hemp; push Not at hemp
        have hb0 := bStar_props B_init hdet0
        have hself := gsDot_row_bStar_self hdet (by omega : lo < k)
        have h0 : gsSqQ B lo (by omega) = 0 := by
          rw [← hself]; unfold gsDot
          have hrep : ∀ col : Fin k, (B ⟨lo, by omega⟩ col : ℚ) = ∑ t : Fin k, (x t : ℚ) * (B_init t col : ℚ) := fun col => by
            rw [hspan col]; push_cast; rfl
          simp_rw [hrep, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun t _ => ?_
          by_cases htl : t.val < lo
          · have heq : ∑ col : Fin k, (x t : ℚ) * (B_init t col : ℚ) * bStar B lo (by omega) col =
                (x t : ℚ) * gsDot (fun col => (B ⟨t.val, t.isLt⟩ col : ℚ)) (bStar B lo (by omega)) := by
              unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by
                rw [← congrFun (hfix t.val t.isLt htl) col]; ring
            rw [heq, gsDot_row_bStar_eq_zero_of_lt hdet htl (by omega), mul_zero]
          · have hx0 : x t = 0 := if htm : t.val < mid then hemp t (by omega) htm else hzero_mid t (by omega)
            rw [hx0]; simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero]
        linarith only [(bStar_props B hdet lo (by omega)).2.1, h0]
      obtain ⟨t0, ht0_l, ht0_m, ht0_ne⟩ := hnz
      have hw_nz : ∃ t : Fin k, lo - 1 ≤ t.val ∧ t.val < mid ∧ w t ≠ 0 :=
        ⟨t0, by omega, ht0_m, by dsimp only [w]; rw [ite_eq_right (by omega)]; exact ht0_ne⟩
      have hmin' := hmin w hw_zero hw_nz
      dsimp only at hmin' ⊢
      -- `v_w = B[lo] + c * B_init[lo - 1]`, whose `π_{lo - 1}` projection equals `bStar B lo + (mu + c) * bStar B (lo - 1)`!
      have hbeq := bStar_eq_of_prefix_eq (by omega : lo ≤ k) hfix
      have hvw : ∀ col : Fin k, (∑ t : Fin k, (w t : ℚ) * (B_init t col : ℚ)) =
          (B ⟨lo, by omega⟩ col : ℚ) + (c : ℚ) * (B_init ⟨lo - 1, by omega⟩ col : ℚ) := fun col => by
        have : ∀ t : Fin k, (w t : ℚ) * (B_init t col : ℚ) =
            (x t : ℚ) * (B_init t col : ℚ) + (if t.val = lo - 1 then (c : ℚ) * (B_init t col : ℚ) else 0) := fun t => by
          dsimp only [w]; split_ifs with h <;> (push_cast; ring)
        simp_rw [this, Finset.sum_add_distrib]
        have h1 : ∑ t : Fin k, (x t : ℚ) * (B_init t col : ℚ) = (B ⟨lo, by omega⟩ col : ℚ) := by
          rw [hspan col]; push_cast; rfl
        have h2 : ∑ t : Fin k, (if t.val = lo - 1 then (c : ℚ) * (B_init t col : ℚ) else 0) =
            (c : ℚ) * (B_init ⟨lo - 1, by omega⟩ col : ℚ) := by
          rw [Finset.sum_eq_single ⟨lo - 1, by omega⟩]
          · simp only [↓reduceIte]
          · intro t _ hne; exact ite_eq_right (fun h => hne (Fin.ext h))
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2]
      set target : Fin k → ℚ := fun col =>
        bStar B lo (by omega) col + (mu + (c : ℚ)) * bStar B (lo - 1) (by omega) col
      have hdiff_orth : ∀ col : Fin k, (∑ t : Fin k, (w t : ℚ) * (B_init t col : ℚ)) - target col =
          ∑ u : Fin (lo - 1), (gsMuQ B lo u.val (by omega) (by omega) + (c : ℚ) * gsMuQ B (lo - 1) u.val (by omega) (by omega)) *
            bStar B_init u.val (by omega) col := fun col => by
        rw [hvw col]
        have h1 : (B ⟨lo, by omega⟩ col : ℚ) = bStar B lo (by omega) col +
            ∑ u : Fin lo, gsMuQ B lo u.val (by omega) (by omega) * bStar B u.val (by omega) col :=
          row_eq_bStar_add_sum (B := B) (by omega : lo < k) col
        have h2 : (B_init ⟨lo - 1, by omega⟩ col : ℚ) = bStar B (lo - 1) (by omega) col +
            ∑ u : Fin (lo - 1), gsMuQ B (lo - 1) u.val (by omega) (by omega) * bStar B u.val (by omega) col := by
          rw [← congrFun (hfix (lo - 1) (by omega) (by omega)) col]
          exact row_eq_bStar_add_sum (B := B) (by omega : lo - 1 < k) col
        have hsplit_sum : ∑ u : Fin lo, gsMuQ B lo u.val (by omega) (by omega) * bStar B u.val (by omega) col =
            (∑ u : Fin (lo - 1), gsMuQ B lo u.val (by omega) (by omega) * bStar B u.val (by omega) col) +
            mu * bStar B (lo - 1) (by omega) col := by
          conv_lhs => rw [show (Finset.univ : Finset (Fin lo)) =
              Finset.image (fun u : Fin (lo - 1) => ⟨u.val, by omega⟩) Finset.univ ∪ {⟨lo - 1, by omega⟩} by
            ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_singleton, true_and, true_iff]
            by_cases hx : x.val < lo - 1
            · exact Or.inl ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
            · exact Or.inr (Fin.ext (by dsimp; omega))]
          rw [Finset.sum_union (by simp only [Finset.disjoint_singleton_right, Finset.mem_image, Finset.mem_univ, true_and, not_exists]; intro u h; have := congrArg Fin.val h; dsimp at this; omega)]
          rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this)),
              Finset.sum_singleton]
        rw [h1, h2, hsplit_sum]; dsimp only [target]
        have hmerge : ∑ u : Fin (lo - 1), (gsMuQ B lo u.val (by omega) (by omega) + (c : ℚ) * gsMuQ B (lo - 1) u.val (by omega) (by omega)) *
              bStar B_init u.val (by omega) col =
            (∑ u : Fin (lo - 1), gsMuQ B lo u.val (by omega) (by omega) * bStar B u.val (by omega) col) +
            (c : ℚ) * ∑ u : Fin (lo - 1), gsMuQ B (lo - 1) u.val (by omega) (by omega) * bStar B u.val (by omega) col := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by rw [hbeq u.val (by omega)]; ring
        rw [hmerge]; ring
      have hb0 := bStar_props B_init hdet0
      have hbB := bStar_props B hdet
      set coeff : Fin (lo - 1) → ℚ := fun u =>
        gsMuQ B lo u.val (by omega) (by omega) + (c : ℚ) * gsMuQ B (lo - 1) u.val (by omega) (by omega)
      have hvw_eq : ∀ col : Fin k, (∑ t : Fin k, (w t : ℚ) * (B_init t col : ℚ)) =
          target col + ∑ u : Fin (lo - 1), coeff u * bStar B_init u.val (by omega) col := fun col => by
        linarith only [hdiff_orth col]
      have ht_orth : ∀ u : Fin (lo - 1), gsDot target (bStar B_init u.val (by omega)) = 0 := fun u => by
        rw [← hbeq u.val (by omega)]; unfold target gsDot
        have : ∀ col : Fin k, (bStar B lo (by omega) col + (mu + (c : ℚ)) * bStar B (lo - 1) (by omega) col) *
              bStar B u.val (by omega) col =
            bStar B lo (by omega) col * bStar B u.val (by omega) col +
            (mu + (c : ℚ)) * (bStar B (lo - 1) (by omega) col * bStar B u.val (by omega) col) := fun col => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : ∑ col : Fin k, bStar B lo (by omega) col * bStar B u.val (by omega) col = 0 :=
          (hbB lo (by omega)).1 u.val (by omega)
        have h2 : ∑ col : Fin k, bStar B (lo - 1) (by omega) col * bStar B u.val (by omega) col = 0 :=
          (hbB (lo - 1) (by omega)).1 u.val u.isLt
        rw [h1, h2]; ring
      have hdot_u : ∀ u : Fin (lo - 1),
          gsDot (fun col => ∑ t : Fin k, (w t : ℚ) * (B_init t col : ℚ)) (bStar B_init u.val (by omega)) =
            coeff u * gsSqQ B_init u.val (by omega) := fun u => by
        unfold gsDot; simp_rw [hvw_eq, add_mul, Finset.sum_add_distrib, Finset.sum_mul]; rw [Finset.sum_comm]
        have h1 : ∑ col : Fin k, target col * bStar B_init u.val (by omega) col = 0 := ht_orth u
        rw [h1, zero_add, Finset.sum_eq_single u]
        · have heq : ∑ col : Fin k, coeff u * bStar B_init u.val (by omega) col * bStar B_init u.val (by omega) col =
              coeff u * gsSqQ B_init u.val (by omega) := by
            unfold gsSqQ gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
          exact heq
        · intro v _ hne
          have hvne : v.val ≠ u.val := fun h => hne (Fin.ext h)
          have hor : gsDot (bStar B_init v.val (by omega)) (bStar B_init u.val (by omega)) = 0 := by
            rcases Nat.lt_or_gt_of_ne hvne with hlt | hgt
            · unfold gsDot; rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]
              exact (hb0 u.val (by omega)).1 v.val hlt
            · exact (hb0 v.val (by omega)).1 u.val hgt
          have heq : ∑ col : Fin k, coeff v * bStar B_init v.val (by omega) col * bStar B_init u.val (by omega) col =
              coeff v * gsDot (bStar B_init v.val (by omega)) (bStar B_init u.val (by omega)) := by
            unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
          rw [heq, hor, mul_zero]
        · intro h; exact absurd (Finset.mem_univ u) h
      have hvv : gsDot (fun col => ∑ t : Fin k, (w t : ℚ) * (B_init t col : ℚ))
            (fun col => ∑ t : Fin k, (w t : ℚ) * (B_init t col : ℚ)) =
          gsDot target target + ∑ u : Fin (lo - 1), (coeff u) ^ 2 * gsSqQ B_init u.val (by omega) := by
        have hcross : gsDot target (fun col => ∑ u : Fin (lo - 1), coeff u * bStar B_init u.val (by omega) col) = 0 := by
          unfold gsDot; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun u _ => ?_
          have heq : ∑ col : Fin k, target col * (coeff u * bStar B_init u.val (by omega) col) =
              coeff u * gsDot target (bStar B_init u.val (by omega)) := by
            unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
          rw [heq, ht_orth u, mul_zero]
        have hsum_sq : gsDot (fun col => ∑ u : Fin (lo - 1), coeff u * bStar B_init u.val (by omega) col)
            (fun col => ∑ u : Fin (lo - 1), coeff u * bStar B_init u.val (by omega) col) =
            ∑ u : Fin (lo - 1), (coeff u) ^ 2 * gsSqQ B_init u.val (by omega) := by
          unfold gsDot; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_eq_single u]
          · unfold gsSqQ gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
          · intro v _ hne
            have hvne : v.val ≠ u.val := fun h => hne (Fin.ext h)
            have hor : gsDot (bStar B_init u.val (by omega)) (bStar B_init v.val (by omega)) = 0 := by
              rcases Nat.lt_or_gt_of_ne hvne with hlt | hgt
              · exact (hb0 u.val (by omega)).1 v.val hlt
              · unfold gsDot; rw [Finset.sum_congr rfl fun col _ => mul_comm _ _]
                exact (hb0 v.val (by omega)).1 u.val hgt
            have heq : ∑ col : Fin k, coeff u * bStar B_init u.val (by omega) col *
                  (coeff v * bStar B_init v.val (by omega) col) =
                (coeff u * coeff v) * gsDot (bStar B_init u.val (by omega)) (bStar B_init v.val (by omega)) := by
              unfold gsDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun col _ => by ring
            rw [heq, hor, mul_zero]
          · intro h; exact absurd (Finset.mem_univ u) h
        unfold gsDot at hcross hsum_sq ⊢
        simp_rw [hvw_eq]
        have : ∀ col : Fin k, (target col + ∑ u : Fin (lo - 1), coeff u * bStar B_init u.val (by omega) col) *
              (target col + ∑ u : Fin (lo - 1), coeff u * bStar B_init u.val (by omega) col) =
            target col * target col +
            2 * (target col * ∑ u : Fin (lo - 1), coeff u * bStar B_init u.val (by omega) col) +
            (∑ u : Fin (lo - 1), coeff u * bStar B_init u.val (by omega) col) *
              (∑ u : Fin (lo - 1), coeff u * bStar B_init u.val (by omega) col) := fun col => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hcross, hsum_sq]; ring
      have hproj_eq : ∑ u : Fin (lo - 1), (gsDot (fun col => ∑ t : Fin k, (w t : ℚ) * (B_init t col : ℚ))
            (bStar B_init u.val (by omega))) ^ 2 / gsSqQ B_init u.val (by omega) =
          ∑ u : Fin (lo - 1), (coeff u) ^ 2 * gsSqQ B_init u.val (by omega) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hdot_u u]
        have hpos := (hb0 u.val (by omega)).2.1
        field_simp [hpos.ne']
      rw [hvv, hproj_eq] at hmin'
      linarith only [hmin']
    have hpow : (4 / 3 : ℚ) ≤ (136 / 100 : ℚ) ^ (hi - lo) := by
      calc (4 / 3 : ℚ) ≤ (136 / 100 : ℚ) ^ 1 := by norm_num
        _ ≤ (136 / 100 : ℚ) ^ (hi - lo) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnn : 0 ≤ gsSqQ B lo (by omega) := (bStar_props B hdet lo (by omega)).2.1.le
    calc gsSqQ B_init (lo - 1) (by omega)
        = (4 / 3 : ℚ) * ((3 / 4 : ℚ) * gsSqQ B_init (lo - 1) (by omega)) := by ring
      _ ≤ (4 / 3 : ℚ) * gsSqQ B lo (by omega) := mul_le_mul_of_nonneg_left h34 (by norm_num)
      _ ≤ (136 / 100 : ℚ) ^ (hi - lo) * gsSqQ B lo (by omega) := mul_le_mul_of_nonneg_right hpow hnn

/-- Exact 3-line Lovász-swap prefix-cap preservation (`#235`):
if `rowSwap (i - 1) i` triggers on a failing Lovász check (so `gsSqQ_new (i - 1) < gsSqQ (i - 1)`),
then `∀ t ≤ j, gsSqQ B' t ≤ B_cap` is preserved! -/
theorem step0_lovasz_swap_preserves_prefix_cap {k j i : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hi : 1 ≤ i) (hik : i < k)
    {B_cap : ℚ} (hcap : ∀ t (ht : t ≤ j) (htk : t < k), gsSqQ B t htk ≤ B_cap)
    (hlt : gsSqQ B i hik + (gsMuQ B i (i - 1) hik (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
      ((FP_DELTA_NUM : ℚ) / (FP_DELTA_DEN : ℚ)) * gsSqQ B (i - 1) (by omega)) :
    ∀ t (ht : t ≤ j) (htk : t < k),
      gsSqQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) t htk ≤ B_cap := by
  have hswap := (fp_swap_decreases_phi_and_preserves_max B hdet hi hik (by decide) (by decide) hlt).2
  intro t ht htk
  by_cases htl : t < i - 1
  · rw [step0_gsSqQ_rowSwap_lt_eq hi hik htl]
    exact hcap t ht htk
  · have hle := hswap t htk
    exact hle.trans (max_le (hcap (i - 1) (by omega) (by omega)) (hcap t ht htk))

end Submission.Tower
