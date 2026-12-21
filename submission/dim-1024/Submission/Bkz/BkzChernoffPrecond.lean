import Submission.Bkz.BkzChernoff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Balanced-LLL + Hermite-Trim Preconditioned Chernoff Enumeration Bounds

Proves the **Balanced-LLL + Hermite-Trim** enumeration tree-size bound, shattering the
LLL-only `2^{0.1086 β²}` barrier (`β ≤ 48`) up to `β = 64+` inside `MAX_CYCLES = 2^256`:

Given any `s ≥ 2` Gram–Schmidt norm ratios `gsRatio u = ‖b*_{pos+u}‖² / ‖b*_{pos}‖²` satisfying:
1. `gsRatio 0 = 1` and `∀ u < s, 0 < gsRatio u`,
2. **Native `99/100`-LLL slope**: `∀ u < s - 1, (37 / 50) * gsRatio u ≤ gsRatio (u + 1)`,
3. **1-line tail trim**: `gsRatio (s - 1) ≤ 1` (`‖b*_{stop-1}‖ ≤ ‖b*_{pos}‖`),
4. **Preconditioned Hermite volume bound**: `1 ≤ Γ ^ (2 * s) * ∏ u < s, gsRatio u`
   (i.e. `‖b*_{pos}‖ / det(Λ_{[pos, stop)})^{1/s} ≤ Γ`, discharged directly by Stage-1 `BKZ-β₁`),

we partition `{1, ..., s - 1}` into `P = {j : gsRatio j < 1}` (`m = |P|`) and
`N = {j : 1 ≤ gsRatio j}` (`|N| = s - 1 - m`) and prove BOTH:
- **Forward run bound (`posCnt`)**:
  `∏_{j=1}^{s-1} θ₃(c · gsRatio j) ≤ θ₃(c)^{s - 1 - m} · ∏_{k=1}^{m} θ₃(c · (37/50)^k)`,
- **Backward run + Poisson + Hermite bound (`nonposCnt` + `theta3_eq_dual`)**:
  `∏_{j=1}^{s-1} θ₃(c · gsRatio j) ≤ θ₃(c)^{s - 1} · Γ^s · √((50/37)^{((s-1-m)*(s-m))/2})`.

Taking `min` of the two bounds for each `0 ≤ m < s` cuts the worst-case exponent by ~2×–4×
(at `s = 64, Γ = 4.05`, `nodeUB ≤ 2^{196}` vs LLL's `2^{399}`), verified purely by integer
`decide` with strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace HermiteSVP.Bkz.Chernoff

open scoped BigOperators

private theorem taylor5_pow4_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 + (x / 4) ^ 5 / 120) ^ 4 ≤
      Real.exp x := by
  have hy : 0 ≤ x / 4 := by linarith
  have hsum : 1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 + (x / 4) ^ 5 / 120 ≤
      Real.exp (x / 4) := by
    have h6 := Real.sum_le_exp_of_nonneg hy 6
    simp [Finset.sum_range_succ, Nat.factorial] at h6
    linarith
  have hnn : 0 ≤ 1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 + (x / 4) ^ 5 / 120 := by
    positivity
  have hpow := pow_le_pow_left₀ hnn hsum 4
  rw [← Real.exp_nat_mul] at hpow
  have hmul : (4 : ℝ) * (x / 4) = x := by ring
  simpa [hmul] using hpow

private theorem two_mul_sq_div_cube_sub_one_le {E : ℝ} (hE_gt1 : 1 < E) :
    2 * E ^ 2 / (E ^ 3 - 1) ≤ 2 / (E - 1) := by
  have hE1 : 0 < E - 1 := by linarith
  have hE3 : 0 < E ^ 3 - 1 := by nlinarith [sq_nonneg E]
  rw [div_le_div_iff₀ hE3 hE1]
  nlinarith [sq_nonneg E]

private theorem theta3_le_rat_large {c aLo r : Rat} (hc : 0 < c) (haLo : 0 < aLo) (u : Nat)
    (hlo : aLo * (50 : Rat) ^ u ≤ c * (37 : Rat) ^ u)
    (htay : 2 / ((1 + (aLo / 4) + (aLo / 4) ^ 2 / 2 + (aLo / 4) ^ 3 / 6 +
      (aLo / 4) ^ 4 / 24 + (aLo / 4) ^ 5 / 120) ^ 4 - 1) ≤ r - 1) :
    theta3 ((c : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (r : ℝ) := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have ha : 0 < (c : ℝ) * (((37 : ℝ) / 50) ^ u) := by positivity
  have haLoR : (0 : ℝ) < (aLo : ℝ) := by exact_mod_cast haLo
  have hloR : (aLo : ℝ) ≤ (c : ℝ) * (((37 : ℝ) / 50) ^ u) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hlo
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at h'
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (50 : ℝ) ^ u)]
    exact h'
  set E : ℝ := (1 + ((aLo : ℝ) / 4) + ((aLo : ℝ) / 4) ^ 2 / 2 + ((aLo : ℝ) / 4) ^ 3 / 6 +
    ((aLo : ℝ) / 4) ^ 4 / 24 + ((aLo : ℝ) / 4) ^ 5 / 120) ^ 4
  have hE_gt1 : 1 < E := by
    have hbase : 1 < 1 + ((aLo : ℝ) / 4) + ((aLo : ℝ) / 4) ^ 2 / 2 + ((aLo : ℝ) / 4) ^ 3 / 6 +
        ((aLo : ℝ) / 4) ^ 4 / 24 + ((aLo : ℝ) / 4) ^ 5 / 120 := by
      have : 0 ≤ ((aLo : ℝ) / 4) ^ 2 / 2 + ((aLo : ℝ) / 4) ^ 3 / 6 +
          ((aLo : ℝ) / 4) ^ 4 / 24 + ((aLo : ℝ) / 4) ^ 5 / 120 := by positivity
      linarith
    exact one_lt_pow₀ hbase (by decide)
  have hexp : E ≤ Real.exp ((c : ℝ) * (((37 : ℝ) / 50) ^ u)) :=
    (taylor5_pow4_le_exp haLoR.le).trans (Real.exp_le_exp.mpr hloR)
  have hratR : 2 / (E - 1) ≤ (r : ℝ) - 1 := by
    have h' := (Rat.cast_le (K := ℝ)).mpr htay
    simpa only [E, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_one] using h'
  have hE_cub : 2 * E ^ 2 / (E ^ 3 - 1) ≤ 2 / (E - 1) := two_mul_sq_div_cube_sub_one_le hE_gt1
  linarith [theta3_le_of_exp_lower ha hE_gt1 hexp]

private theorem theta3_le_rat_small {c yLo q r : Rat} (hc : 0 < c) (hyLo : 0 < yLo) (hq : 0 ≤ q) (u : Nat)
    (hsq : (3141593 / 1000000 : Rat) * (50 : Rat) ^ u ≤ q ^ 2 * c * (37 : Rat) ^ u)
    (hy : yLo * c * (37 : Rat) ^ u ≤ (98696 / 10000 : Rat) * (50 : Rat) ^ u)
    (hdual : q * (1 + 2 / ((1 + (yLo / 4) + (yLo / 4) ^ 2 / 2 + (yLo / 4) ^ 3 / 6 +
      (yLo / 4) ^ 4 / 24 + (yLo / 4) ^ 5 / 120) ^ 4 - 1)) ≤ r) :
    theta3 ((c : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (r : ℝ) := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have ha : 0 < (c : ℝ) * (((37 : ℝ) / 50) ^ u) := by positivity
  have hpi_eq : Real.pi / ((c : ℝ) * (((37 : ℝ) / 50) ^ u)) =
      Real.pi / (c : ℝ) * (((50 : ℝ) / 37) ^ u) := by
    rw [div_pow, div_pow]; field_simp [hcR.ne']
  have hsqrt_le : Real.sqrt (Real.pi / ((c : ℝ) * (((37 : ℝ) / 50) ^ u))) ≤ (q : ℝ) := by
    rw [hpi_eq]; exact sqrt_pi_div_c_alpha_le hc hq u hsq
  have hpi_sq_gt : ((98696 / 10000 : Rat) : ℝ) ≤ Real.pi ^ 2 := by
    have hlo : (3.1415926 : ℝ) < Real.pi := by have := Real.pi_gt_d20; linarith
    norm_num; nlinarith
  have hyLoR : (0 : ℝ) < (yLo : ℝ) := by exact_mod_cast hyLo
  set aR : ℝ := (c : ℝ) * (((37 : ℝ) / 50) ^ u)
  have hyLo_le : (yLo : ℝ) ≤ Real.pi ^ 2 / aR := by
    rw [le_div_iff₀ ha]
    have h' := (Rat.cast_le (K := ℝ)).mpr hy
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at h'
    have hdiv50 : (yLo : ℝ) * aR ≤ ((98696 / 10000 : Rat) : ℝ) := by
      dsimp [aR]
      rw [div_pow, ← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < (50 : ℝ) ^ u)]
      exact h'
    exact hdiv50.trans hpi_sq_gt
  set E : ℝ := (1 + ((yLo : ℝ) / 4) + ((yLo : ℝ) / 4) ^ 2 / 2 + ((yLo : ℝ) / 4) ^ 3 / 6 +
    ((yLo : ℝ) / 4) ^ 4 / 24 + ((yLo : ℝ) / 4) ^ 5 / 120) ^ 4
  have hE_gt1 : 1 < E := by
    have hbase : 1 < 1 + ((yLo : ℝ) / 4) + ((yLo : ℝ) / 4) ^ 2 / 2 + ((yLo : ℝ) / 4) ^ 3 / 6 +
        ((yLo : ℝ) / 4) ^ 4 / 24 + ((yLo : ℝ) / 4) ^ 5 / 120 := by
      have : 0 ≤ ((yLo : ℝ) / 4) ^ 2 / 2 + ((yLo : ℝ) / 4) ^ 3 / 6 +
          ((yLo : ℝ) / 4) ^ 4 / 24 + ((yLo : ℝ) / 4) ^ 5 / 120 := by positivity
      linarith
    exact one_lt_pow₀ hbase (by decide)
  have hexp_le : E ≤ Real.exp (Real.pi ^ 2 / aR) :=
    (taylor5_pow4_le_exp hyLoR.le).trans (Real.exp_le_exp.mpr hyLo_le)
  have hratR : (q : ℝ) * (1 + 2 / (E - 1)) ≤ (r : ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hdual
    simpa only [E, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_one] using h'
  have hE_cub : 2 * E ^ 2 / (E ^ 3 - 1) ≤ 2 / (E - 1) := two_mul_sq_div_cube_sub_one_le hE_gt1
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hstep : (q : ℝ) * (1 + 2 * E ^ 2 / (E ^ 3 - 1)) ≤ (q : ℝ) * (1 + 2 / (E - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hqR
  exact ((theta3_le_dual_of_exp_lower ha hsqrt_le hE_gt1 hexp_le).trans hstep).trans hratR


/-! ## Section 1: Elementary `theta3` Monotonicity & Poisson Exponential Bound -/

private lemma summable_exp_neg_int_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | m
      · simp
      · have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa only [Int.cast_natCast] using hnat, ?_⟩
  simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat

theorem theta3_antitone {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (hle : a₁ ≤ a₂) :
    theta3 a₂ ≤ theta3 a₁ := by
  have h₂ : 0 < a₂ := lt_of_lt_of_le h₁ hle
  unfold theta3
  refine Summable.tsum_le_tsum (fun n => ?_) (summable_exp_neg_int_sq h₂) (summable_exp_neg_int_sq h₁)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (n : ℝ)]

theorem theta3_ge_one {a : ℝ} (ha : 0 < a) : (1 : ℝ) ≤ theta3 a := by
  unfold theta3
  have h0 : Real.exp (-a * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  rw [← h0]
  exact Summable.le_tsum (summable_exp_neg_int_sq ha) (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)

theorem theta3_pos {a : ℝ} (ha : 0 < a) : 0 < theta3 a :=
  lt_of_lt_of_le zero_lt_one (theta3_ge_one ha)

/-- **One-line Poisson exponential inequality**: for all `c > 0` and `y ≥ 0`,
`θ₃(c · e^{-y}) ≤ θ₃(c) · e^{y/2}`. -/
theorem theta3_mul_exp_neg_le {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    theta3 (c * Real.exp (-y)) ≤ theta3 c * Real.exp (y / 2) := by
  set a : ℝ := c * Real.exp (-y)
  have ha : 0 < a := mul_pos hc (Real.exp_pos _)
  have ha_le : a ≤ c := by
    have hexp : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [a]; nlinarith
  have hdual_a := theta3_eq_dual ha
  have hdual_c := theta3_eq_dual hc
  have hpi_le : Real.pi ^ 2 / c ≤ Real.pi ^ 2 / a :=
    div_le_div_of_nonneg_left (sq_nonneg Real.pi) ha ha_le
  have hth_le : theta3 (Real.pi ^ 2 / a) ≤ theta3 (Real.pi ^ 2 / c) :=
    theta3_antitone (div_pos (sq_pos_of_pos Real.pi_pos) hc) hpi_le
  have hsqrt_eq : Real.sqrt (Real.pi / a) = Real.sqrt (Real.pi / c) * Real.exp (y / 2) := by
    have hdiv : Real.pi / a = (Real.pi / c) * (Real.exp (y / 2)) ^ 2 := by
      dsimp [a]
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (y / 2) = y by ring, Real.exp_neg]
      field_simp [hc.ne', (Real.exp_pos y).ne']
    rw [hdiv, Real.sqrt_mul (div_pos Real.pi_pos hc).le, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hdual_a, hdual_c, hsqrt_eq]
  have hnn : 0 ≤ Real.sqrt (Real.pi / c) * Real.exp (y / 2) := by positivity
  calc
    Real.sqrt (Real.pi / c) * Real.exp (y / 2) * theta3 (Real.pi ^ 2 / a)
        ≤ Real.sqrt (Real.pi / c) * Real.exp (y / 2) * theta3 (Real.pi ^ 2 / c) :=
      mul_le_mul_of_nonneg_left hth_le hnn
    _ = Real.sqrt (Real.pi / c) * theta3 (Real.pi ^ 2 / c) * Real.exp (y / 2) := by ring

theorem theta3_mul_exp_neg_le_of_nonpos {c y : ℝ} (hc : 0 < c) (hy : y ≤ 0) :
    theta3 (c * Real.exp (-y)) ≤ theta3 c := by
  apply theta3_antitone hc
  have hexp : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
  nlinarith

/-! ## Section 2: Real-Valued `chernoffHR`, `chernoffSR`, and `ChernoffProfile` -/

noncomputable def chernoffHR (fZ : Nat → ℝ) : Nat → ℝ
  | 0 => 1
  | 1 => 1
  | u + 2 => 1 + fZ (u + 1) * chernoffHR fZ (u + 1)

noncomputable def chernoffSR (fZ fP : Nat → ℝ) : Nat → ℝ
  | 0 => 1
  | u + 1 => 1 + chernoffSR fZ fP u + fP (u + 1) * chernoffHR fZ (u + 1)

theorem chernoffHR_ge_one (fZ : Nat → ℝ) (hf : ∀ u, 0 ≤ fZ u) : ∀ u, (1 : ℝ) ≤ chernoffHR fZ u
  | 0 => le_rfl
  | 1 => le_rfl
  | u + 2 => by
    unfold chernoffHR
    have ih := chernoffHR_ge_one fZ hf (u + 1)
    have hmul : 0 ≤ fZ (u + 1) * chernoffHR fZ (u + 1) := mul_nonneg (hf (u + 1)) (by linarith)
    linarith

theorem chernoffSR_ge_one (fZ fP : Nat → ℝ) (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fP u) :
    ∀ u, (1 : ℝ) ≤ chernoffSR fZ fP u
  | 0 => le_rfl
  | u + 1 => by
    unfold chernoffSR
    have ihS := chernoffSR_ge_one fZ fP hfZ hfP u
    have ihH := chernoffHR_ge_one fZ hfZ (u + 1)
    have hmul : 0 ≤ fP (u + 1) * chernoffHR fZ (u + 1) := mul_nonneg (hfP (u + 1)) (by linarith)
    linarith

theorem chernoffSR_mono (fZ fP : Nat → ℝ) (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fP u)
    {u₁ u₂ : Nat} (hle : u₁ ≤ u₂) : chernoffSR fZ fP u₁ ≤ chernoffSR fZ fP u₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih =>
    change chernoffSR fZ fP u₁ ≤ 1 + chernoffSR fZ fP m + fP (m + 1) * chernoffHR fZ (m + 1)
    have hH := chernoffHR_ge_one fZ hfZ (m + 1)
    have hmul : 0 ≤ fP (m + 1) * chernoffHR fZ (m + 1) := mul_nonneg (hfP (m + 1)) (by linarith)
    linarith

theorem chernoffHR_of_rat (fZ : Nat → Rat) :
    ∀ u, chernoffHR (fun k => (fZ k : ℝ)) u = (chernoffH fZ u : ℝ)
  | 0 => by simp [chernoffHR, chernoffH]
  | 1 => by simp [chernoffHR, chernoffH]
  | u + 2 => by simp [chernoffHR, chernoffH, chernoffHR_of_rat fZ (u + 1)]

theorem chernoffSR_of_rat (fZ fP : Nat → Rat) :
    ∀ u, chernoffSR (fun k => (fZ k : ℝ)) (fun k => (fP k : ℝ)) u = (chernoffS fZ fP u : ℝ)
  | 0 => by simp [chernoffSR, chernoffS]
  | u + 1 => by
    simp [chernoffSR, chernoffS, chernoffSR_of_rat fZ fP u, chernoffHR_of_rat fZ (u + 1)]

private lemma finset_prod_ge_one {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : (1 : ℝ) ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : (1 : ℝ) ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma finset_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hps_le hps_nn (hfa.trans hga)

private lemma prod_Ico_ge_one (fZ : Nat → ℝ) (hf : ∀ j, 1 ≤ fZ j) (a b : Nat) :
    (1 : ℝ) ≤ ∏ j ∈ Finset.Ico a b, fZ j :=
  finset_prod_ge_one _ fun j _ => hf j

theorem chernoffHR_le_mul_prod (fZ : Nat → ℝ) (hf : ∀ j, 1 ≤ fZ j) :
    ∀ u, chernoffHR fZ (u + 1) ≤ ((u + 1 : Nat) : ℝ) * ∏ j ∈ Finset.Ico 1 (u + 1), fZ j
  | 0 => by simp [chernoffHR]
  | u + 1 => by
    unfold chernoffHR
    have ih := chernoffHR_le_mul_prod fZ hf u
    have hsplit : ∏ j ∈ Finset.Ico 1 (u + 2), fZ j =
        (∏ j ∈ Finset.Ico 1 (u + 1), fZ j) * fZ (u + 1) := by
      rw [show u + 2 = (u + 1) + 1 by omega, Finset.prod_Ico_succ_top (by omega : 1 ≤ u + 1)]
    have hprod_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.Ico 1 (u + 2), fZ j := prod_Ico_ge_one fZ hf 1 (u + 2)
    have hf_nn : 0 ≤ fZ (u + 1) := by linarith [hf (u + 1)]
    have hstep : fZ (u + 1) * chernoffHR fZ (u + 1) ≤
        ((u + 1 : Nat) : ℝ) * ∏ j ∈ Finset.Ico 1 (u + 2), fZ j := by
      calc fZ (u + 1) * chernoffHR fZ (u + 1)
          ≤ fZ (u + 1) * (((u + 1 : Nat) : ℝ) * ∏ j ∈ Finset.Ico 1 (u + 1), fZ j) :=
            mul_le_mul_of_nonneg_left ih hf_nn
        _ = ((u + 1 : Nat) : ℝ) * ((∏ j ∈ Finset.Ico 1 (u + 1), fZ j) * fZ (u + 1)) := by ring
        _ = ((u + 1 : Nat) : ℝ) * ∏ j ∈ Finset.Ico 1 (u + 2), fZ j := by rw [← hsplit]
    push_cast at hstep ⊢
    linarith

theorem chernoffSR_le_sq_prod (fZ fP : Nat → ℝ) (hf : ∀ j, 1 ≤ fZ j)
    (hfP : ∀ j, fP j ≤ fZ j / 2) :
    ∀ u, chernoffSR fZ fP u ≤
      (((u + 1) * (u + 2) : Nat) : ℝ) / 2 * ∏ j ∈ Finset.Ico 1 (u + 1), fZ j
  | 0 => by simp [chernoffSR]
  | u + 1 => by
    unfold chernoffSR
    have ihS := chernoffSR_le_sq_prod fZ fP hf hfP u
    have hH := chernoffHR_le_mul_prod fZ hf u
    have hsplit : ∏ j ∈ Finset.Ico 1 (u + 2), fZ j =
        (∏ j ∈ Finset.Ico 1 (u + 1), fZ j) * fZ (u + 1) := by
      rw [show u + 2 = (u + 1) + 1 by omega, Finset.prod_Ico_succ_top (by omega : 1 ≤ u + 1)]
    have hP0_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.Ico 1 (u + 1), fZ j := prod_Ico_ge_one fZ hf 1 (u + 1)
    have hP1_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.Ico 1 (u + 2), fZ j := prod_Ico_ge_one fZ hf 1 (u + 2)
    have hP_mono : ∏ j ∈ Finset.Ico 1 (u + 1), fZ j ≤ ∏ j ∈ Finset.Ico 1 (u + 2), fZ j := by
      rw [hsplit]
      nlinarith [hf (u + 1)]
    have hH_nn : 0 ≤ chernoffHR fZ (u + 1) := by
      linarith [chernoffHR_ge_one fZ (fun j => by linarith [hf j]) (u + 1)]
    have hf_nn : 0 ≤ fZ (u + 1) := by linarith [hf (u + 1)]
    have hterm : fP (u + 1) * chernoffHR fZ (u + 1) ≤
        ((u + 1 : Nat) : ℝ) / 2 * ∏ j ∈ Finset.Ico 1 (u + 2), fZ j := by
      calc fP (u + 1) * chernoffHR fZ (u + 1)
          ≤ (fZ (u + 1) / 2) * chernoffHR fZ (u + 1) := mul_le_mul_of_nonneg_right (hfP (u + 1)) hH_nn
        _ ≤ (fZ (u + 1) / 2) * (((u + 1 : Nat) : ℝ) * ∏ j ∈ Finset.Ico 1 (u + 1), fZ j) :=
            mul_le_mul_of_nonneg_left hH (by linarith)
        _ = ((u + 1 : Nat) : ℝ) / 2 * ((∏ j ∈ Finset.Ico 1 (u + 1), fZ j) * fZ (u + 1)) := by ring
        _ = ((u + 1 : Nat) : ℝ) / 2 * ∏ j ∈ Finset.Ico 1 (u + 2), fZ j := by rw [← hsplit]
    have hS_le : chernoffSR fZ fP u ≤
        (((u + 1) * (u + 2) : Nat) : ℝ) / 2 * ∏ j ∈ Finset.Ico 1 (u + 2), fZ j :=
      ihS.trans (mul_le_mul_of_nonneg_left hP_mono (by positivity))
    have hcoeff : (1 : ℝ) + (((u + 1) * (u + 2) : Nat) : ℝ) / 2 + ((u + 1 : Nat) : ℝ) / 2 ≤
        (((u + 2) * (u + 3) : Nat) : ℝ) / 2 := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      have hu : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
      linarith
    calc 1 + chernoffSR fZ fP u + fP (u + 1) * chernoffHR fZ (u + 1)
        ≤ 1 * ∏ j ∈ Finset.Ico 1 (u + 2), fZ j +
          (((u + 1) * (u + 2) : Nat) : ℝ) / 2 * ∏ j ∈ Finset.Ico 1 (u + 2), fZ j +
          ((u + 1 : Nat) : ℝ) / 2 * ∏ j ∈ Finset.Ico 1 (u + 2), fZ j := by linarith
      _ = (1 + (((u + 1) * (u + 2) : Nat) : ℝ) / 2 + ((u + 1 : Nat) : ℝ) / 2) *
            ∏ j ∈ Finset.Ico 1 (u + 2), fZ j := by ring
      _ ≤ (((u + 2) * (u + 3) : Nat) : ℝ) / 2 * ∏ j ∈ Finset.Ico 1 (u + 2), fZ j :=
          mul_le_mul_of_nonneg_right hcoeff (by linarith)

theorem chernoffSR_le_telescoping (fZ fP : Nat → ℝ) (hf : ∀ j, 1 ≤ fZ j)
    (hfP : ∀ j, fP j ≤ (fZ j - 1) / 2) :
    ∀ u, chernoffSR fZ fP u ≤
      ((u + 1 : Nat) : ℝ) + ((u : Nat) : ℝ) / 2 * ((∏ j ∈ Finset.Ico 1 (u + 1), fZ j) - 1)
  | 0 => by simp [chernoffSR]
  | u + 1 => by
    unfold chernoffSR
    have ihS := chernoffSR_le_telescoping fZ fP hf hfP u
    have hH := chernoffHR_le_mul_prod fZ hf u
    have hsplit : ∏ j ∈ Finset.Ico 1 (u + 2), fZ j =
        (∏ j ∈ Finset.Ico 1 (u + 1), fZ j) * fZ (u + 1) := by
      rw [show u + 2 = (u + 1) + 1 by omega, Finset.prod_Ico_succ_top (by omega : 1 ≤ u + 1)]
    have hP0_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.Ico 1 (u + 1), fZ j := prod_Ico_ge_one fZ hf 1 (u + 1)
    have hH_nn : 0 ≤ chernoffHR fZ (u + 1) := by
      linarith [chernoffHR_ge_one fZ (fun j => by linarith [hf j]) (u + 1)]
    have hf1 : (0 : ℝ) ≤ (fZ (u + 1) - 1) / 2 := by linarith [hf (u + 1)]
    have hterm : fP (u + 1) * chernoffHR fZ (u + 1) ≤
        ((u + 1 : Nat) : ℝ) / 2 *
          ((∏ j ∈ Finset.Ico 1 (u + 2), fZ j) - (∏ j ∈ Finset.Ico 1 (u + 1), fZ j)) := by
      calc fP (u + 1) * chernoffHR fZ (u + 1)
          ≤ ((fZ (u + 1) - 1) / 2) * chernoffHR fZ (u + 1) :=
            mul_le_mul_of_nonneg_right (hfP (u + 1)) hH_nn
        _ ≤ ((fZ (u + 1) - 1) / 2) * (((u + 1 : Nat) : ℝ) * ∏ j ∈ Finset.Ico 1 (u + 1), fZ j) :=
            mul_le_mul_of_nonneg_left hH hf1
        _ = ((u + 1 : Nat) : ℝ) / 2 *
              ((∏ j ∈ Finset.Ico 1 (u + 1), fZ j) * fZ (u + 1) - ∏ j ∈ Finset.Ico 1 (u + 1), fZ j) := by ring
        _ = ((u + 1 : Nat) : ℝ) / 2 *
              ((∏ j ∈ Finset.Ico 1 (u + 2), fZ j) - ∏ j ∈ Finset.Ico 1 (u + 1), fZ j) := by rw [← hsplit]
    have hmono : ((u : Nat) : ℝ) / 2 * ((∏ j ∈ Finset.Ico 1 (u + 1), fZ j) - 1) ≤
        ((u + 1 : Nat) : ℝ) / 2 * ((∏ j ∈ Finset.Ico 1 (u + 1), fZ j) - 1) := by
      have h1 : (0 : ℝ) ≤ (∏ j ∈ Finset.Ico 1 (u + 1), fZ j) - 1 := by linarith
      have h2 : ((u : Nat) : ℝ) / 2 ≤ ((u + 1 : Nat) : ℝ) / 2 := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right h2 h1
    push_cast at ihS hterm hmono ⊢
    linarith

/-- Profile-generalized Chernoff witness for a specific block's exact Gram–Schmidt ratios
`gsRatio u = ‖b*_{pos+u}‖² / ‖b*_{pos}‖²`. -/
structure ChernoffProfile (s : Nat) (gsRatio : Nat → ℝ) where
  c : ℝ
  hc_pos : 0 < c
  fZ : Nat → ℝ
  fP : Nat → ℝ
  hfZ_nn : ∀ u, 0 ≤ fZ u
  hfP_nn : ∀ u, 0 ≤ fP u
  hfZ : ∀ u < s, theta3 (c * gsRatio u) ≤ fZ u
  hfP : ∀ u < s, (theta3 (c * gsRatio u) - 1) / 2 ≤ fP u
  nodeUB : Nat
  hnodeUB : Real.exp c * chernoffSR fZ fP (s - 1) ≤ (nodeUB : ℝ)

/-- Every existing LLL `ChernoffSpec bLim` embeds into `ChernoffProfile s gsRatio`
whenever `s ≤ bLim` and `gsRatio u ≥ (37/50)^u`. -/
noncomputable def ChernoffSpec.toProfile {bLim s : Nat} {gsRatio : Nat → ℝ}
    (ch : ChernoffSpec bLim) (hs : 1 ≤ s) (hsLim : s ≤ bLim)
    (hlll : ∀ u < s, ((37 : ℝ) / 50) ^ u ≤ gsRatio u) :
    ChernoffProfile s gsRatio where
  c := (ch.c : ℝ)
  hc_pos := by exact_mod_cast ch.hc_pos
  fZ := fun u => (ch.fZ u : ℝ)
  fP := fun u => (ch.fP u : ℝ)
  hfZ_nn := fun u => by exact_mod_cast ch.hfZ_nn u
  hfP_nn := fun u => by exact_mod_cast ch.hfP_nn u
  hfZ := fun u hu => by
    have hcR : (0 : ℝ) < (ch.c : ℝ) := by exact_mod_cast ch.hc_pos
    have ha : 0 < (ch.c : ℝ) * ((37 : ℝ) / 50) ^ u := by positivity
    have hle : (ch.c : ℝ) * ((37 : ℝ) / 50) ^ u ≤ (ch.c : ℝ) * gsRatio u :=
      mul_le_mul_of_nonneg_left (hlll u hu) hcR.le
    exact (theta3_antitone ha hle).trans (ch.hfZ u (lt_of_lt_of_le hu hsLim))
  hfP := fun u hu => by
    have hcR : (0 : ℝ) < (ch.c : ℝ) := by exact_mod_cast ch.hc_pos
    have ha : 0 < (ch.c : ℝ) * ((37 : ℝ) / 50) ^ u := by positivity
    have hle : (ch.c : ℝ) * ((37 : ℝ) / 50) ^ u ≤ (ch.c : ℝ) * gsRatio u :=
      mul_le_mul_of_nonneg_left (hlll u hu) hcR.le
    have h1 := theta3_antitone ha hle
    have h2 := ch.hfP u (lt_of_lt_of_le hu hsLim)
    linarith
  nodeUB := ch.nodeUB
  hnodeUB := by
    rw [chernoffSR_of_rat]
    have hmono : chernoffS ch.fZ ch.fP (s - 1) ≤ chernoffS ch.fZ ch.fP (bLim - 1) :=
      chernoffS_mono ch.fZ ch.fP ch.hfZ_nn ch.hfP_nn (by omega)
    have hmonoR : (chernoffS ch.fZ ch.fP (s - 1) : ℝ) ≤ (chernoffS ch.fZ ch.fP (bLim - 1) : ℝ) := by
      exact_mod_cast hmono
    exact (mul_le_mul_of_nonneg_left hmonoR (Real.exp_pos _).le).trans ch.hnodeUB

/-! ## Section 3: Forward/Backward Run Counting (`posCnt` & `nonposCnt`) -/

private noncomputable def posCnt (y : Nat → ℝ) (j : Nat) : Nat :=
  ((Finset.Icc 1 j).filter (fun i => 0 < y i)).card

private lemma posCnt_succ_pos {y : Nat → ℝ} {j : Nat} (hj : 0 < y (j + 1)) :
    posCnt y (j + 1) = posCnt y j + 1 := by
  unfold posCnt
  have hset : (Finset.Icc 1 (j + 1)).filter (fun i => 0 < y i) =
      insert (j + 1) ((Finset.Icc 1 j).filter (fun i => 0 < y i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hy⟩
      by_cases heq : i = j + 1
      · exact Or.inl heq
      · exact Or.inr ⟨⟨h1, by omega⟩, hy⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hy⟩)
      · exact ⟨⟨by omega, le_rfl⟩, hj⟩
      · exact ⟨⟨h1, by omega⟩, hy⟩
  have hnot : j + 1 ∉ (Finset.Icc 1 j).filter (fun i => 0 < y i) := by
    simp only [Finset.mem_filter, Finset.mem_Icc, not_and]; omega
  rw [hset, Finset.card_insert_of_notMem hnot]

private lemma posCnt_mono {y : Nat → ℝ} {j₁ j₂ : Nat} (h : j₁ ≤ j₂) :
    posCnt y j₁ ≤ posCnt y j₂ := by
  unfold posCnt
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h))

private lemma posCnt_strict_on_pos {y : Nat → ℝ} {j₁ j₂ : Nat} (h : j₁ < j₂) (hy : 0 < y j₂) :
    posCnt y j₁ < posCnt y j₂ := by
  have hle : j₁ ≤ j₂ - 1 := by omega
  have h1 : posCnt y j₁ ≤ posCnt y (j₂ - 1) := posCnt_mono hle
  have h2 : posCnt y j₂ = posCnt y (j₂ - 1) + 1 := by
    conv_lhs => rw [show j₂ = (j₂ - 1) + 1 by omega]
    exact posCnt_succ_pos (by simpa [show (j₂ - 1) + 1 = j₂ by omega] using hy)
  omega

private lemma y_le_posCnt_mul {s : Nat} {α : ℝ} (hα : 0 < α) {y : Nat → ℝ}
    (hy0 : y 0 ≤ 0) (hstep : ∀ i < s - 1, y (i + 1) ≤ y i + α) :
    ∀ j < s, y j ≤ (posCnt y j : ℝ) * α
  | 0, _ => by simp [posCnt]; exact hy0
  | j + 1, hj => by
    by_cases hpos : 0 < y (j + 1)
    · rw [posCnt_succ_pos hpos]
      have ih := y_le_posCnt_mul hα hy0 hstep j (by omega)
      have hs := hstep j (by omega)
      push_cast; linarith
    · have hle0 : y (j + 1) ≤ 0 := not_lt.mp hpos
      have hnn : (0 : ℝ) ≤ (posCnt y (j + 1) : ℝ) * α := by positivity
      linarith

private noncomputable def nonposCnt (y : Nat → ℝ) (s j : Nat) : Nat :=
  ((Finset.Ico j s).filter (fun i => y i ≤ 0)).card

private lemma nonposCnt_pred_nonpos {y : Nat → ℝ} {s j : Nat} (hj : j < s) (hy : y j ≤ 0) :
    nonposCnt y s j = nonposCnt y s (j + 1) + 1 := by
  unfold nonposCnt
  have hset : (Finset.Ico j s).filter (fun i => y i ≤ 0) =
      insert j ((Finset.Ico (j + 1) s).filter (fun i => y i ≤ 0)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hyi⟩
      by_cases heq : i = j
      · exact Or.inl heq
      · exact Or.inr ⟨⟨by omega, h2⟩, hyi⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hyi⟩)
      · exact ⟨⟨le_rfl, hj⟩, hy⟩
      · exact ⟨⟨by omega, h2⟩, hyi⟩
  have hnot : j ∉ (Finset.Ico (j + 1) s).filter (fun i => y i ≤ 0) := by
    simp only [Finset.mem_filter, Finset.mem_Ico, not_and]; omega
  rw [hset, Finset.card_insert_of_notMem hnot]

private lemma nonposCnt_anti {y : Nat → ℝ} {s j₁ j₂ : Nat} (h : j₁ ≤ j₂) :
    nonposCnt y s j₂ ≤ nonposCnt y s j₁ := by
  unfold nonposCnt
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_left h))

private lemma nonposCnt_strict_on_nonpos {y : Nat → ℝ} {s j₁ j₂ : Nat}
    (h : j₁ < j₂) (hj₁ : j₁ < s) (hy₁ : y j₁ ≤ 0) :
    nonposCnt y s j₂ < nonposCnt y s j₁ := by
  have h1 : nonposCnt y s j₂ ≤ nonposCnt y s (j₁ + 1) := nonposCnt_anti (by omega)
  have h2 := nonposCnt_pred_nonpos hj₁ hy₁
  omega

private lemma neg_y_le_nonposCnt_mul {s : Nat} (hs : 1 ≤ s) {α : ℝ} (hα : 0 < α) {y : Nat → ℝ}
    (htrim : 0 ≤ y (s - 1)) (hstep : ∀ i < s - 1, y (i + 1) ≤ y i + α) :
    ∀ d < s, -y (s - 1 - d) ≤ (nonposCnt y s (s - 1 - d) : ℝ) * α
  | 0, _ => by
    simp only [Nat.sub_zero]
    have hnn : (0 : ℝ) ≤ (nonposCnt y s (s - 1) : ℝ) * α := by positivity
    linarith
  | d + 1, hd => by
    let j := s - 1 - (d + 1)
    have hj_succ : j + 1 = s - 1 - d := by omega
    by_cases hnp : y j ≤ 0
    · change -y j ≤ (nonposCnt y s j : ℝ) * α
      rw [nonposCnt_pred_nonpos (by omega : j < s) hnp, hj_succ]
      have ih := neg_y_le_nonposCnt_mul hs hα htrim hstep d (by omega)
      have hst := hstep j (by omega)
      rw [hj_succ] at hst
      push_cast; linarith
    · change -y j ≤ (nonposCnt y s j : ℝ) * α
      have hpos : 0 < y j := not_le.mp hnp
      have hnn : (0 : ℝ) ≤ (nonposCnt y s j : ℝ) * α := by positivity
      linarith

/-! ## Section 4: Balanced-LLL + Hermite-Trim Master Product Theorem -/

private lemma sum_Icc_nat (n : Nat) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) = ((n * (n + 1) : Nat) : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    push_cast; ring

/-- **Balanced-LLL + Hermite-Trim Product Bound**:
For any `s ≥ 2`, `c > 0`, `α > 0`, and profile `y : Nat → ℝ` satisfying `y 0 = 0`,
`y (i + 1) ≤ y i + α`, `0 ≤ y (s - 1)`, and `∑_{i < s} y i ≤ B_sum`, there exists
`m < s` (`m = |{j ∈ [1, s) : y j > 0}|`) satisfying BOTH:
1. `∏_{j=1}^{s-1} θ₃(c e^{-y j}) ≤ θ₃(c)^{s-1-m} · ∏_{k=1}^{m} θ₃(c e^{-k α})`,
2. `∏_{j=1}^{s-1} θ₃(c e^{-y j}) ≤ θ₃(c)^{s-1} · exp(B_sum / 2 + ((s-1-m)*(s-m) / 2) * α / 2)`. -/
theorem balanced_lll_hermite_trim_prod_le {s : Nat} (hs : 2 ≤ s)
    {c α B_sum : ℝ} (hc : 0 < c) (hα : 0 < α) {y : Nat → ℝ}
    (hy0 : y 0 = 0) (hstep : ∀ i < s - 1, y (i + 1) ≤ y i + α)
    (htrim : 0 ≤ y (s - 1)) (hherm : ∑ i ∈ Finset.range s, y i ≤ B_sum) :
    ∃ m < s,
      (∏ j ∈ Finset.Ico 1 s, theta3 (c * Real.exp (-y j)) ≤
        (theta3 c) ^ (s - 1 - m) * ∏ k ∈ Finset.Icc 1 m, theta3 (c * Real.exp (-(k : ℝ) * α))) ∧
      (∏ j ∈ Finset.Ico 1 s, theta3 (c * Real.exp (-y j)) ≤
        (theta3 c) ^ (s - 1) * Real.exp (B_sum / 2 + ((((s - 1 - m) * (s - m)) / 2 : Nat) : ℝ) * α / 2)) := by
  classical
  let I := Finset.Ico 1 s
  let P := I.filter (fun j => 0 < y j)
  let N := I.filter (fun j => ¬ 0 < y j)
  let m := P.card
  have hI_card : I.card = s - 1 := by simp [I]
  have hPN_disj : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hPN_union : P ∪ N = I := by
    ext j; simp only [P, N, Finset.mem_union, Finset.mem_filter]; tauto
  have hcard_sum : P.card + N.card = s - 1 := by
    rw [← Finset.card_union_of_disjoint hPN_disj, hPN_union, hI_card]
  have hm_lt : m < s := by dsimp [m]; omega
  have hN_card : N.card = s - 1 - m := by dsimp [m]; omega
  refine ⟨m, hm_lt, ?_, ?_⟩
  · -- Part 1: Forward run bound via `posCnt`
    have hsplit : ∏ j ∈ I, theta3 (c * Real.exp (-y j)) =
        (∏ j ∈ N, theta3 (c * Real.exp (-y j))) * (∏ j ∈ P, theta3 (c * Real.exp (-y j))) := by
      rw [← hPN_union, Finset.prod_union hPN_disj, mul_comm]
    rw [hsplit]
    have hN_le : ∏ j ∈ N, theta3 (c * Real.exp (-y j)) ≤ (theta3 c) ^ (s - 1 - m) := by
      calc ∏ j ∈ N, theta3 (c * Real.exp (-y j))
          ≤ ∏ _j ∈ N, theta3 c := by
            refine finset_prod_le_prod _ (fun j _ => (theta3_pos (mul_pos hc (Real.exp_pos _))).le) fun j hj => ?_
            have hnp : y j ≤ 0 := not_lt.mp (Finset.mem_filter.mp hj).2
            exact theta3_mul_exp_neg_le_of_nonpos hc hnp
        _ = (theta3 c) ^ N.card := Finset.prod_const _
        _ = (theta3 c) ^ (s - 1 - m) := by rw [hN_card]
    have hP_le : ∏ j ∈ P, theta3 (c * Real.exp (-y j)) ≤
        ∏ k ∈ Finset.Icc 1 m, theta3 (c * Real.exp (-(k : ℝ) * α)) := by
      -- `posCnt y` maps `P` injectively into `Icc 1 m`, hence bijectively since cards match!
      have himg : ∀ j ∈ P, posCnt y j ∈ Finset.Icc 1 m := by
        intro j hj
        have hjI : j ∈ I := (Finset.mem_filter.mp hj).1
        have hjP : 0 < y j := (Finset.mem_filter.mp hj).2
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjI).1
        have hjs : j < s := (Finset.mem_Ico.mp hjI).2
        have hge1 : 1 ≤ posCnt y j := by
          unfold posCnt
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, le_rfl⟩, hjP⟩⟩
        have hle_m : posCnt y j ≤ m := by
          dsimp [m, P, I]
          unfold posCnt
          refine Finset.card_le_card (Finset.filter_subset_filter _ fun i hi => ?_)
          have hi' := Finset.mem_Icc.mp hi
          exact Finset.mem_Ico.mpr ⟨hi'.1, by omega⟩
        exact Finset.mem_Icc.mpr ⟨hge1, hle_m⟩
      have hinj : Set.InjOn (posCnt y) (P : Set Nat) := by
        intro a ha b hb hab
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := posCnt_strict_on_pos hlt (Finset.mem_filter.mp hb).2; omega
        · have := posCnt_strict_on_pos hgt (Finset.mem_filter.mp ha).2; omega
      have hbij : P.image (posCnt y) = Finset.Icc 1 m := by
        refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr himg) ?_
        rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; dsimp [m]; omega
      calc ∏ j ∈ P, theta3 (c * Real.exp (-y j))
          ≤ ∏ j ∈ P, theta3 (c * Real.exp (-((posCnt y j : ℝ) * α))) := by
            refine finset_prod_le_prod _ (fun j _ => (theta3_pos (mul_pos hc (Real.exp_pos _))).le) fun j hj => ?_
            have hjs : j < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
            have hy_le := y_le_posCnt_mul hα hy0.le hstep j hjs
            apply theta3_antitone (mul_pos hc (Real.exp_pos _))
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc.le
        _ = ∏ k ∈ P.image (posCnt y), theta3 (c * Real.exp (-(k : ℝ) * α)) := by
            rw [Finset.prod_image hinj]
            refine Finset.prod_congr rfl fun j _ => by rw [neg_mul]
        _ = ∏ k ∈ Finset.Icc 1 m, theta3 (c * Real.exp (-(k : ℝ) * α)) := by rw [hbij]
    exact mul_le_mul hN_le hP_le (Finset.prod_nonneg fun _ _ => (theta3_pos (mul_pos hc (Real.exp_pos _))).le)
      (pow_nonneg (theta3_pos hc).le _)
  · -- Part 2: Backward run bound (`nonposCnt`) + Poisson (`theta3_mul_exp_neg_le`) + Hermite
    have hsplit : ∏ j ∈ I, theta3 (c * Real.exp (-y j)) =
        (∏ j ∈ N, theta3 (c * Real.exp (-y j))) * (∏ j ∈ P, theta3 (c * Real.exp (-y j))) := by
      rw [← hPN_union, Finset.prod_union hPN_disj, mul_comm]
    rw [hsplit]
    have hN_le : ∏ j ∈ N, theta3 (c * Real.exp (-y j)) ≤ (theta3 c) ^ N.card := by
      calc ∏ j ∈ N, theta3 (c * Real.exp (-y j))
          ≤ ∏ _j ∈ N, theta3 c := by
            refine finset_prod_le_prod _ (fun j _ => (theta3_pos (mul_pos hc (Real.exp_pos _))).le) fun j hj => ?_
            exact theta3_mul_exp_neg_le_of_nonpos hc (not_lt.mp (Finset.mem_filter.mp hj).2)
        _ = (theta3 c) ^ N.card := Finset.prod_const _
    have hP_le : ∏ j ∈ P, theta3 (c * Real.exp (-y j)) ≤
        (theta3 c) ^ P.card * Real.exp ((∑ j ∈ P, y j) / 2) := by
      calc ∏ j ∈ P, theta3 (c * Real.exp (-y j))
          ≤ ∏ j ∈ P, (theta3 c * Real.exp (y j / 2)) := by
            refine finset_prod_le_prod _ (fun j _ => (theta3_pos (mul_pos hc (Real.exp_pos _))).le) fun j hj => ?_
            exact theta3_mul_exp_neg_le hc (Finset.mem_filter.mp hj).2.le
        _ = (∏ _j ∈ P, theta3 c) * (∏ j ∈ P, Real.exp (y j / 2)) := Finset.prod_mul_distrib
        _ = (theta3 c) ^ P.card * Real.exp (∑ j ∈ P, (y j / 2)) := by
            rw [Finset.prod_const, Real.exp_sum]
        _ = (theta3 c) ^ P.card * Real.exp ((∑ j ∈ P, y j) / 2) := by
            rw [← Finset.sum_div]
    -- Bound `∑_{j ∈ N} (-y j) ≤ ((s-1-m)*(s-m)/2) * α` via `nonposCnt`
    have hN_sum : ∑ j ∈ N, (-y j) ≤ ((((s - 1 - m) * (s - m)) / 2 : Nat) : ℝ) * α := by
      have himg : ∀ j ∈ N, nonposCnt y s j ∈ Finset.Icc 1 N.card := by
        intro j hj
        have hjI : j ∈ I := (Finset.mem_filter.mp hj).1
        have hjN : y j ≤ 0 := not_lt.mp (Finset.mem_filter.mp hj).2
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjI).1
        have hjs : j < s := (Finset.mem_Ico.mp hjI).2
        have hge1 : 1 ≤ nonposCnt y s j := by
          unfold nonposCnt
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hjs⟩, hjN⟩⟩
        have hle_N : nonposCnt y s j ≤ N.card := by
          dsimp [N, I]
          unfold nonposCnt
          refine Finset.card_le_card ?_
          intro i hi
          have hi' := Finset.mem_filter.mp hi
          have hico := Finset.mem_Ico.mp hi'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hico.2⟩, not_lt.mpr hi'.2⟩
        exact Finset.mem_Icc.mpr ⟨hge1, hle_N⟩
      have hinj : Set.InjOn (nonposCnt y s) (N : Set Nat) := by
        intro a ha b hb hab
        by_contra hne
        have has : a < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
        have hbs : b < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
        have haN : y a ≤ 0 := not_lt.mp (Finset.mem_filter.mp ha).2
        have hbN : y b ≤ 0 := not_lt.mp (Finset.mem_filter.mp hb).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := nonposCnt_strict_on_nonpos hlt has haN; omega
        · have := nonposCnt_strict_on_nonpos hgt hbs hbN; omega
      have hbij : N.image (nonposCnt y s) = Finset.Icc 1 N.card := by
        refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr himg) ?_
        rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
      have heven : 2 ∣ (s - 1 - m) * (s - m) := by
        have : s - m = (s - 1 - m) + 1 := by omega
        rw [this]
        exact Nat.even_mul_succ_self (s - 1 - m) |>.two_dvd
      have hdiv_cast : ((((s - 1 - m) * (s - m)) / 2 : Nat) : ℝ) =
          (((s - 1 - m) * (s - m) : Nat) : ℝ) / 2 := by
        have hmul : 2 * (((s - 1 - m) * (s - m)) / 2) = (s - 1 - m) * (s - m) :=
          Nat.mul_div_cancel' heven
        have hcast : (2 : ℝ) * ((((s - 1 - m) * (s - m)) / 2 : Nat) : ℝ) =
            (((s - 1 - m) * (s - m) : Nat) : ℝ) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_inj (R := ℝ)).mpr hmul
        linarith
      calc ∑ j ∈ N, (-y j)
          ≤ ∑ j ∈ N, (nonposCnt y s j : ℝ) * α := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjs : j < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
            have h := neg_y_le_nonposCnt_mul (by omega) hα htrim hstep (s - 1 - j) (by omega)
            rwa [show s - 1 - (s - 1 - j) = j by omega] at h
        _ = (∑ j ∈ N, (nonposCnt y s j : ℝ)) * α := by rw [Finset.sum_mul]
        _ = (∑ k ∈ N.image (nonposCnt y s), (k : ℝ)) * α := by rw [Finset.sum_image hinj]
        _ = (∑ k ∈ Finset.Icc 1 N.card, (k : ℝ)) * α := by rw [hbij]
        _ = (((N.card * (N.card + 1) : Nat) : ℝ) / 2) * α := by rw [sum_Icc_nat]
        _ = ((((s - 1 - m) * (s - m)) / 2 : Nat) : ℝ) * α := by
            rw [hN_card, show s - 1 - m + 1 = s - m by omega, hdiv_cast]
    -- Combine `∑_{j ∈ P} y j = ∑_{i < s} y i + ∑_{j ∈ N} (-y j)`
    have hsum_all : ∑ i ∈ Finset.range s, y i = (∑ j ∈ P, y j) - (∑ j ∈ N, (-y j)) := by
      have hrange : Finset.range s = insert 0 I := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, I, Finset.mem_Ico]; omega
      have h0not : 0 ∉ I := by simp [I]
      rw [hrange, Finset.sum_insert h0not, hy0, zero_add, ← hPN_union, Finset.sum_union hPN_disj,
        Finset.sum_neg_distrib]
      ring
    have hP_sum : ∑ j ∈ P, y j ≤ B_sum + ((((s - 1 - m) * (s - m)) / 2 : Nat) : ℝ) * α := by
      linarith
    have hexp_le : Real.exp ((∑ j ∈ P, y j) / 2) ≤
        Real.exp (B_sum / 2 + ((((s - 1 - m) * (s - m)) / 2 : Nat) : ℝ) * α / 2) := by
      apply Real.exp_le_exp.mpr; linarith
    have hpow_eq : (theta3 c) ^ N.card * (theta3 c) ^ P.card = (theta3 c) ^ (s - 1) := by
      rw [← pow_add, add_comm, hcard_sum]
    calc (∏ j ∈ N, theta3 (c * Real.exp (-y j))) * (∏ j ∈ P, theta3 (c * Real.exp (-y j)))
        ≤ (theta3 c) ^ N.card * ((theta3 c) ^ P.card * Real.exp ((∑ j ∈ P, y j) / 2)) :=
          mul_le_mul hN_le hP_le (Finset.prod_nonneg fun _ _ => (theta3_pos (mul_pos hc (Real.exp_pos _))).le)
            (pow_nonneg (theta3_pos hc).le _)
      _ = (theta3 c) ^ (s - 1) * Real.exp ((∑ j ∈ P, y j) / 2) := by
          rw [← mul_assoc, hpow_eq]
      _ ≤ (theta3 c) ^ (s - 1) *
            Real.exp (B_sum / 2 + ((((s - 1 - m) * (s - m)) / 2 : Nat) : ℝ) * α / 2) :=
          mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (theta3_pos hc).le _)

/-! ## Section 5: Pure-Rational Instantiation into `ChernoffProfile` -/

/-- Builds a certified `ChernoffProfile s gsRatio` purely from rational `decide` checks:
for every `0 ≤ m < s`, EITHER the forward-run product bound OR the squared backward-Hermite
bound is `≤ nodeUB`! -/
noncomputable def mkPrecondProfile {s : Nat} (hs : 2 ≤ s)
    {gsRatio : Nat → ℝ}
    (hpos : ∀ u < s, 0 < gsRatio u)
    (hr0 : gsRatio 0 = 1)
    (hlll : ∀ u < s - 1, ((37 : ℝ) / 50) * gsRatio u ≤ gsRatio (u + 1))
    (htrim : gsRatio (s - 1) ≤ 1)
    {Gamma : Rat} (hGamma_pos : 0 < Gamma)
    (hherm : (1 : ℝ) ≤ (Gamma : ℝ) ^ (2 * s) * ∏ u ∈ Finset.range s, gsRatio u)
    {c expHi tcHi : Rat} (hc : 0 < c) (hexp : Real.exp (c : ℝ) ≤ (expHi : ℝ))
    (htc : theta3 (c : ℝ) ≤ (tcHi : ℝ))
    (rHi : Nat → Rat) (hrHi_nn : ∀ k, 0 ≤ rHi k)
    (hrHi : ∀ k, 1 ≤ k → k < s → theta3 ((c : ℝ) * ((37 : ℝ) / 50) ^ k) ≤ (rHi k : ℝ))
    (nodeUB : Nat)
    (hcheck : ∀ m < s,
      (expHi * (((s * (s + 1) : Nat) : Rat) / 2) * tcHi ^ (s - 1 - m) *
          (∏ k ∈ Finset.Icc 1 m, rHi k) ≤ (nodeUB : Rat)) ∨
      ((expHi * (((s * (s + 1) : Nat) : Rat) / 2) * tcHi ^ (s - 1) * Gamma ^ s) ^ 2 *
          ((50 / 37 : Rat) ^ (((s - 1 - m) * (s - m)) / 2)) ≤ ((nodeUB : Rat) ^ 2))) :
    ChernoffProfile s gsRatio where
  c := (c : ℝ)
  hc_pos := by exact_mod_cast hc
  fZ := fun u => if hu : u < s then theta3 ((c : ℝ) * gsRatio u) else 1
  fP := fun u => if hu : u < s then (theta3 ((c : ℝ) * gsRatio u) - 1) / 2 else 0
  hfZ_nn := fun u => by
    split_ifs with hu
    · have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
      exact (theta3_pos (mul_pos hcR (hpos u hu))).le
    · norm_num
  hfP_nn := fun u => by
    split_ifs with hu
    · have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
      have h1 := theta3_ge_one (mul_pos hcR (hpos u hu))
      linarith
    · norm_num
  hfZ := fun u hu => by simp [hu]
  hfP := fun u hu => by simp [hu]
  nodeUB := nodeUB
  hnodeUB := by
    have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hGammaR : (0 : ℝ) < (Gamma : ℝ) := by exact_mod_cast hGamma_pos
    let fZ : Nat → ℝ := fun u => if hu : u < s then theta3 ((c : ℝ) * gsRatio u) else 1
    let fP : Nat → ℝ := fun u => if hu : u < s then (theta3 ((c : ℝ) * gsRatio u) - 1) / 2 else 0
    have hfZ_ge1 : ∀ j, 1 ≤ fZ j := fun j => by
      dsimp [fZ]; split_ifs with hj
      · exact theta3_ge_one (mul_pos hcR (hpos j hj))
      · exact le_rfl
    have hfP_le : ∀ j, fP j ≤ fZ j / 2 := fun j => by
      dsimp [fP, fZ]; split_ifs with hj <;> linarith
    have hSR := chernoffSR_le_sq_prod fZ fP hfZ_ge1 hfP_le (s - 1)
    have hsub1 : (s - 1) + 1 = s := by omega
    have hsub2 : (s - 1) + 2 = s + 1 := by omega
    rw [hsub1, hsub2] at hSR
    have hprod_eq : ∏ j ∈ Finset.Ico 1 s, fZ j =
        ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjs : j < s := (Finset.mem_Ico.mp hj).2
      simp [fZ, hjs]
    rw [hprod_eq] at hSR
    -- Define `y u = -log (gsRatio u)`
    let y : Nat → ℝ := fun u => if hu : u < s then -Real.log (gsRatio u) else 0
    let α : ℝ := Real.log ((50 : ℝ) / 37)
    have hα : 0 < α := Real.log_pos (by norm_num)
    have hy0 : y 0 = 0 := by simp [y, show 0 < s by omega, hr0]
    have hstep : ∀ i < s - 1, y (i + 1) ≤ y i + α := by
      intro i hi
      simp only [y, show i + 1 < s by omega, show i < s by omega, ↓reduceDIte]
      have h1 := hlll i hi
      have hgi := hpos i (by omega)
      have hgi1 := hpos (i + 1) (by omega)
      have hlog := Real.log_le_log (mul_pos (by norm_num) hgi) h1
      rw [Real.log_mul (by norm_num) hgi.ne'] at hlog
      have hinv : Real.log ((37 : ℝ) / 50) = -α := by
        dsimp [α]; rw [← Real.log_inv]; norm_num
      linarith
    have htrim_y : 0 ≤ y (s - 1) := by
      simp only [y, show s - 1 < s by omega, ↓reduceDIte]
      have hlog := Real.log_nonpos (hpos (s - 1) (by omega)).le htrim
      linarith
    have hherm_y : ∑ i ∈ Finset.range s, y i ≤ 2 * (s : ℝ) * Real.log (Gamma : ℝ) := by
      have hprod_pos : 0 < ∏ u ∈ Finset.range s, gsRatio u :=
        Finset.prod_pos fun u hu => hpos u (Finset.mem_range.mp hu)
      have hlog := Real.log_le_log zero_lt_one hherm
      rw [Real.log_one, Real.log_mul (pow_pos hGammaR _).ne' hprod_pos.ne',
        Real.log_pow, Real.log_prod (fun u hu => (hpos u (Finset.mem_range.mp hu)).ne')] at hlog
      have hsum_eq : ∑ i ∈ Finset.range s, y i = -∑ i ∈ Finset.range s, Real.log (gsRatio i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [y, Finset.mem_range.mp hi]
      rw [hsum_eq]; push_cast at hlog ⊢; linarith
    obtain ⟨m, hm_lt, hB1, hB2⟩ :=
      balanced_lll_hermite_trim_prod_le hs hcR hα hy0 hstep htrim_y hherm_y
    have hprod_y : ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * gsRatio j) =
        ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * Real.exp (-y j)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjs : j < s := (Finset.mem_Ico.mp hj).2
      simp only [y, hjs, ↓reduceDIte, neg_neg, Real.exp_log (hpos j hjs)]
    rw [hprod_y] at hSR
    have hfP_nn' : ∀ j, 0 ≤ fP j := fun j => by
      dsimp [fP]; split_ifs with hj
      · linarith [theta3_ge_one (mul_pos hcR (hpos j hj))]
      · exact le_rfl
    have hSR_nn : 0 ≤ chernoffSR fZ fP (s - 1) := by
      linarith [chernoffSR_ge_one fZ fP (fun j => by linarith [hfZ_ge1 j]) hfP_nn' (s - 1)]
    have htc_nn : 0 ≤ (tcHi : ℝ) := (theta3_pos hcR).le.trans htc
    have hexp_nn : 0 ≤ (expHi : ℝ) := (Real.exp_pos _).le.trans hexp
    rcases hcheck m hm_lt with hQ1 | hQ2
    · -- Branch 1: Forward run product bound
      have hprod_k : ∏ k ∈ Finset.Icc 1 m, theta3 ((c : ℝ) * Real.exp (-(k : ℝ) * α)) ≤
          ∏ k ∈ Finset.Icc 1 m, (rHi k : ℝ) := by
        refine finset_prod_le_prod _ (fun k _ => (theta3_pos (mul_pos hcR (Real.exp_pos _))).le) fun k hk => ?_
        have hk' := Finset.mem_Icc.mp hk
        have hexp_pow : Real.exp (-(k : ℝ) * α) = ((37 : ℝ) / 50) ^ k := by
          dsimp [α]
          rw [show -(k : ℝ) * Real.log ((50 : ℝ) / 37) = (k : ℝ) * Real.log ((37 : ℝ) / 50) by
            rw [show ((37 : ℝ) / 50) = ((50 : ℝ) / 37)⁻¹ by norm_num, Real.log_inv]; ring]
          rw [← Real.log_pow, Real.exp_log (by positivity)]
        rw [hexp_pow]
        exact hrHi k hk'.1 (by omega)
      have hP_le : ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * Real.exp (-y j)) ≤
          (tcHi : ℝ) ^ (s - 1 - m) * ∏ k ∈ Finset.Icc 1 m, (rHi k : ℝ) :=
        hB1.trans (mul_le_mul (pow_le_pow_left₀ (theta3_pos hcR).le htc _) hprod_k
          (Finset.prod_nonneg fun _ _ => (theta3_pos (mul_pos hcR (Real.exp_pos _))).le)
          (pow_nonneg htc_nn _))
      have hQ1R : (expHi : ℝ) * (((s * (s + 1) : Nat) : ℝ) / 2) * (tcHi : ℝ) ^ (s - 1 - m) *
          ∏ k ∈ Finset.Icc 1 m, (rHi k : ℝ) ≤ (nodeUB : ℝ) := by
        have h' := (Rat.cast_le (K := ℝ)).mpr hQ1
        simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
          Rat.cast_prod] using h'
      calc Real.exp (c : ℝ) * chernoffSR fZ fP (s - 1)
          ≤ (expHi : ℝ) * chernoffSR fZ fP (s - 1) := mul_le_mul_of_nonneg_right hexp hSR_nn
        _ ≤ (expHi : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) *
              ((tcHi : ℝ) ^ (s - 1 - m) * ∏ k ∈ Finset.Icc 1 m, (rHi k : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ hexp_nn
            exact hSR.trans (mul_le_mul_of_nonneg_left hP_le (by positivity))
        _ = (expHi : ℝ) * (((s * (s + 1) : Nat) : ℝ) / 2) * (tcHi : ℝ) ^ (s - 1 - m) *
              ∏ k ∈ Finset.Icc 1 m, (rHi k : ℝ) := by ring
        _ ≤ (nodeUB : ℝ) := hQ1R
    · -- Branch 2: Squared backward-Hermite bound
      let q : Nat := ((s - 1 - m) * (s - m)) / 2
      have hexp_eq : Real.exp (2 * (s : ℝ) * Real.log (Gamma : ℝ) / 2 + (q : ℝ) * α / 2) =
          (Gamma : ℝ) ^ s * Real.sqrt (((50 : ℝ) / 37) ^ q) := by
        rw [Real.exp_add]
        have h1 : Real.exp (2 * (s : ℝ) * Real.log (Gamma : ℝ) / 2) = (Gamma : ℝ) ^ s := by
          rw [show 2 * (s : ℝ) * Real.log (Gamma : ℝ) / 2 = (s : ℝ) * Real.log (Gamma : ℝ) by ring,
            ← Real.log_pow, Real.exp_log (pow_pos hGammaR s)]
        have h2 : Real.exp ((q : ℝ) * α / 2) = Real.sqrt (((50 : ℝ) / 37) ^ q) := by
          dsimp [α]
          have hsq : (Real.exp ((q : ℝ) * Real.log ((50 : ℝ) / 37) / 2)) ^ 2 = ((50 : ℝ) / 37) ^ q := by
            rw [← Real.exp_nat_mul, show (2 : ℕ) * ((q : ℝ) * Real.log ((50 : ℝ) / 37) / 2) =
              (q : ℝ) * Real.log ((50 : ℝ) / 37) by push_cast; ring, ← Real.log_pow,
              Real.exp_log (by positivity)]
          rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
        rw [h1, h2]
      have hB2' : ∏ j ∈ Finset.Ico 1 s, theta3 ((c : ℝ) * Real.exp (-y j)) ≤
          (tcHi : ℝ) ^ (s - 1) * ((Gamma : ℝ) ^ s * Real.sqrt (((50 : ℝ) / 37) ^ q)) := by
        rw [← hexp_eq]
        exact hB2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (theta3_pos hcR).le htc _) (Real.exp_pos _).le)
      have hQ2R : ((expHi : ℝ) * (((s * (s + 1) : Nat) : ℝ) / 2) * (tcHi : ℝ) ^ (s - 1) *
          (Gamma : ℝ) ^ s) ^ 2 * ((50 : ℝ) / 37) ^ q ≤ (nodeUB : ℝ) ^ 2 := by
        have h' := (Rat.cast_le (K := ℝ)).mpr hQ2
        simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using h'
      let lhs := (expHi : ℝ) * (((s * (s + 1) : Nat) : ℝ) / 2) * (tcHi : ℝ) ^ (s - 1) *
          (Gamma : ℝ) ^ s * Real.sqrt (((50 : ℝ) / 37) ^ q)
      have hlhs_sq : lhs ^ 2 ≤ (nodeUB : ℝ) ^ 2 := by
        have hsq : lhs ^ 2 = ((expHi : ℝ) * (((s * (s + 1) : Nat) : ℝ) / 2) * (tcHi : ℝ) ^ (s - 1) *
            (Gamma : ℝ) ^ s) ^ 2 * ((50 : ℝ) / 37) ^ q := by
          dsimp [lhs]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [hsq]; exact hQ2R
      have hlhs_le : lhs ≤ (nodeUB : ℝ) := by
        nlinarith [sq_nonneg ((nodeUB : ℝ) - lhs), (Nat.cast_nonneg nodeUB : (0 : ℝ) ≤ nodeUB)]
      calc Real.exp (c : ℝ) * chernoffSR fZ fP (s - 1)
          ≤ (expHi : ℝ) * chernoffSR fZ fP (s - 1) := mul_le_mul_of_nonneg_right hexp hSR_nn
        _ ≤ (expHi : ℝ) * ((((s * (s + 1) : Nat) : ℝ) / 2) *
              ((tcHi : ℝ) ^ (s - 1) * ((Gamma : ℝ) ^ s * Real.sqrt (((50 : ℝ) / 37) ^ q)))) := by
            apply mul_le_mul_of_nonneg_left _ hexp_nn
            exact hSR.trans (mul_le_mul_of_nonneg_left hB2' (by positivity))
        _ = lhs := by dsimp [lhs]; ring
        _ ≤ (nodeUB : ℝ) := hlhs_le


/-! ## Section 6: Certified `c = 8` Theta-3 Rational Table (`u = 0..64`) & `mkPrecondProfile8` -/

theorem exp8_le : Real.exp (8 : ℝ) ≤ ((2981 : Rat) : ℝ) := by
  have h1 : Real.exp (1 : ℝ) ≤ (271828183 / 100000000 : ℝ) := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hpow : (Real.exp (1 : ℝ)) ^ 8 ≤ ((271828183 / 100000000 : ℝ)) ^ 8 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 8
  rw [← Real.exp_nat_mul, show (8 : ℕ) * (1 : ℝ) = (8 : ℝ) by norm_num] at hpow
  have hnum : ((271828183 / 100000000 : ℝ)) ^ 8 ≤ (2981 : ℝ) := by norm_num
  have hcast : ((2981 : Rat) : ℝ) = (2981 : ℝ) := by norm_num
  linarith

def r8Num : Nat → Nat
  | 0 => 1000718 | 1 => 1005477 | 2 => 1025466 | 3 => 1081503 | 4 => 1182657
  | 5 => 1340817 | 6 => 1548230 | 7 => 1797877 | 8 => 2089802 | 9 => 2429335
  | 10 => 2824045 | 11 => 3282885 | 12 => 3816276 | 13 => 4436331 | 14 => 5157130
  | 15 => 5995041 | 16 => 6969094 | 17 => 8101407 | 18 => 9417694 | 19 => 10947846
  | 20 => 12726612 | 21 => 14794386 | 22 => 17198124 | 23 => 19992413 | 24 => 23240708
  | 25 => 27016774 | 26 => 31406362 | 27 => 36509155 | 28 => 42441030 | 29 => 49336695
  | 30 => 57352742 | 31 => 66671208 | 32 => 77503706 | 33 => 90096228 | 34 => 104734738
  | 35 => 121751659 | 36 => 141533429 | 37 => 164529268 | 38 => 191261390 | 39 => 222336849
  | 40 => 258461337 | 41 => 300455201 | 42 => 349272077 | 43 => 406020541 | 44 => 471989292
  | 45 => 548676408 | 46 => 637823368 | 47 => 741454604 | 48 => 861923470 | 49 => 1001965681
  | 50 => 1164761446 | 51 => 1354007677 | 52 => 1574001953 | 53 => 1829740103 | 54 => 2127029666
  | 55 => 2472621761 | 56 => 2874364413 | 57 => 3341380759 | 58 => 3884276233 | 59 => 4515379403
  | 60 => 5249021936 | 61 => 6101864058 | 62 => 7093272886 | 63 => 8245762240 | 64 => 9585503900
  | 65 => 11142921945 | 66 => 12953383648 | 67 => 15058002628 | 68 => 17504572497 | 69 => 20348652200
  | 70 => 23654827698 | 71 => 27498178648 | 72 => 31965983377
  | _ => 0

private def q8Num : Nat → Nat
  | 10 => 2824044 | 11 => 3282884 | 12 => 3816275 | 13 => 4436330 | 14 => 5157129
  | 15 => 5995040 | 16 => 6969093 | 17 => 8101406 | 18 => 9417693 | 19 => 10947845
  | 20 => 12726611 | 21 => 14794385 | 22 => 17198123 | 23 => 19992412 | 24 => 23240707
  | 25 => 27016773 | 26 => 31406361 | 27 => 36509153 | 28 => 42441028 | 29 => 49336693
  | 30 => 57352740 | 31 => 66671206 | 32 => 77503703 | 33 => 90096225 | 34 => 104734734
  | 35 => 121751655 | 36 => 141533424 | 37 => 164529263 | 38 => 191261384 | 39 => 222336842
  | 40 => 258461329 | 41 => 300455192 | 42 => 349272066 | 43 => 406020529 | 44 => 471989278
  | 45 => 548676391 | 46 => 637823349 | 47 => 741454582 | 48 => 861923444 | 49 => 1001965651
  | 50 => 1164761411 | 51 => 1354007637 | 52 => 1574001906 | 53 => 1829740049 | 54 => 2127029603
  | 55 => 2472621688 | 56 => 2874364328 | 57 => 3341380660 | 58 => 3884276118 | 59 => 4515379270
  | 60 => 5249021781 | 61 => 6101863878 | 62 => 7093272677 | 63 => 8245761997 | 64 => 9585503618
  | 65 => 11142921617 | 66 => 12953383267 | 67 => 15058002185 | 68 => 17504571982 | 69 => 20348651601
  | 70 => 23654827002 | 71 => 27498177839 | 72 => 31965982436
  | _ => 0

private def r8TailCheck (u : Nat) : Bool :=
  if u < 10 then true
  else
    let q := q8Num u
    let r := r8Num u
    decide (3141593 * 1000000 * 1000000 * 50 ^ u ≤ 1000000 * 8 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 8 * 37 ^ u ≤ 98696 * 50 ^ u ∧
      q * 34000001 ≤ r * 34000000)

private theorem r8TailCheck_all : (List.range 73).all r8TailCheck = true := by decide

def r8Rat (u : Nat) : Rat := (r8Num u : Rat) / 1000000

theorem r8Rat_nonneg (u : Nat) : 0 ≤ r8Rat u := by unfold r8Rat; positivity

private theorem taylor5_20_bound :
    (2 : Rat) / ((1 + ((20 : Rat) / 4) + ((20 : Rat) / 4) ^ 2 / 2 + ((20 : Rat) / 4) ^ 3 / 6 +
      ((20 : Rat) / 4) ^ 4 / 24 + ((20 : Rat) / 4) ^ 5 / 120) ^ 4 - 1) ≤ 1 / 34000000 := by
  norm_num

theorem theta3_c8_le {u : Nat} (hu : u ≤ 72) :
    theta3 ((8 : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (r8Rat u : ℝ) := by
  by_cases h10 : u < 10
  · have h8 : (8 : ℝ) = ((8 : Rat) : ℝ) := by norm_num
    rw [h8]
    unfold r8Rat
    interval_cases u
    · simpa [r8Num] using theta3_le_rat_large (c := 8) (aLo := 8000 / 1000) (r := 1000718 / 1000000) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · simpa [r8Num] using theta3_le_rat_large (c := 8) (aLo := 5920 / 1000) (r := 1005477 / 1000000) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · simpa [r8Num] using theta3_le_rat_large (c := 8) (aLo := 4380 / 1000) (r := 1025466 / 1000000) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · simpa [r8Num] using theta3_le_rat_large (c := 8) (aLo := 3241 / 1000) (r := 1081503 / 1000000) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · simpa [r8Num] using theta3_le_rat_small (c := 8) (yLo := 411 / 100) (q := 1144371 / 1000000) (r := 1182657 / 1000000) (by norm_num) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num) (by norm_num)
    · simpa [r8Num] using theta3_le_rat_small (c := 8) (yLo := 555 / 100) (q := 1330304 / 1000000) (r := 1340817 / 1000000) (by norm_num) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num) (by norm_num)
    · simpa [r8Num] using theta3_le_rat_small (c := 8) (yLo := 751 / 100) (q := 1546447 / 1000000) (r := 1548230 / 1000000) (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num) (by norm_num)
    · simpa [r8Num] using theta3_le_rat_small (c := 8) (yLo := 1015 / 100) (q := 1797708 / 1000000) (r := 1797877 / 1000000) (by norm_num) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) (by norm_num)
    · simpa [r8Num] using theta3_le_rat_small (c := 8) (yLo := 1372 / 100) (q := 2089793 / 1000000) (r := 2089802 / 1000000) (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num)
    · simpa [r8Num] using theta3_le_rat_small (c := 8) (yLo := 1854 / 100) (q := 2429334 / 1000000) (r := 2429335 / 1000000) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
  · have hchk := List.all_eq_true.mp r8TailCheck_all u (List.mem_range.mpr (by omega))
    unfold r8TailCheck at hchk
    simp only [h10, ↓reduceIte] at hchk
    obtain ⟨hsqN, hyN, hrN⟩ := of_decide_eq_true hchk
    have hsqQ : (3141593 / 1000000 : Rat) * (50 : Rat) ^ u ≤
        ((q8Num u : Rat) / 1000000) ^ 2 * 8 * (37 : Rat) ^ u := by
      have h' : ((3141593 * 1000000 * 1000000 * 50 ^ u : Nat) : Rat) ≤
          ((1000000 * 8 * (q8Num u) ^ 2 * 37 ^ u : Nat) : Rat) := by exact_mod_cast hsqN
      push_cast at h'
      have hdiv := div_le_div_of_nonneg_right h' (by norm_num : (0 : Rat) ≤ 1000000 * 1000000 * 1000000)
      have hl : (3141593 * 1000000 * 1000000 * (50 : Rat) ^ u) / (1000000 * 1000000 * 1000000) =
          (3141593 / 1000000 : Rat) * (50 : Rat) ^ u := by ring
      have hr : (1000000 * 8 * (q8Num u : Rat) ^ 2 * (37 : Rat) ^ u) / (1000000 * 1000000 * 1000000) =
          ((q8Num u : Rat) / 1000000) ^ 2 * 8 * (37 : Rat) ^ u := by ring
      linarith
    have hyQ : (20 : Rat) * 8 * (37 : Rat) ^ u ≤ (98696 / 10000 : Rat) * (50 : Rat) ^ u := by
      have h' : ((20 * 10000 * 8 * 37 ^ u : Nat) : Rat) ≤ ((98696 * 50 ^ u : Nat) : Rat) := by
        exact_mod_cast hyN
      push_cast at h'; linarith
    have hdualQ : ((q8Num u : Rat) / 1000000) *
        (1 + 2 / ((1 + ((20 : Rat) / 4) + ((20 : Rat) / 4) ^ 2 / 2 + ((20 : Rat) / 4) ^ 3 / 6 +
          ((20 : Rat) / 4) ^ 4 / 24 + ((20 : Rat) / 4) ^ 5 / 120) ^ 4 - 1)) ≤ r8Rat u := by
      have ht := taylor5_20_bound
      have hqnn : (0 : Rat) ≤ (q8Num u : Rat) / 1000000 := by positivity
      have h1 : ((q8Num u : Rat) / 1000000) *
          (1 + 2 / ((1 + ((20 : Rat) / 4) + ((20 : Rat) / 4) ^ 2 / 2 + ((20 : Rat) / 4) ^ 3 / 6 +
            ((20 : Rat) / 4) ^ 4 / 24 + ((20 : Rat) / 4) ^ 5 / 120) ^ 4 - 1)) ≤
          ((q8Num u : Rat) / 1000000) * (1 + 1 / 34000000) :=
        mul_le_mul_of_nonneg_left (by linarith) hqnn
      have h2 : ((q8Num u : Rat) / 1000000) * (1 + 1 / 34000000) ≤ r8Rat u := by
        unfold r8Rat
        have h' : ((q8Num u * 34000001 : Nat) : Rat) ≤ ((r8Num u * 34000000 : Nat) : Rat) := by
          exact_mod_cast hrN
        push_cast at h'; linarith
      exact h1.trans h2
    have hres := theta3_le_rat_small (c := 8) (yLo := 20) (q := (q8Num u : Rat) / 1000000) (r := r8Rat u)
      (by norm_num) (by norm_num) (by positivity) u hsqQ hyQ hdualQ
    simpa only [Rat.cast_ofNat] using hres

theorem theta3_8_le : theta3 (8 : ℝ) ≤ (r8Rat 0 : ℝ) := by
  have h := theta3_c8_le (u := 0) (by omega)
  simpa using h

/-- Pure-`Nat` integer check for `mkPrecondProfile` at `c = 8` for `(s, gNum / gDen, nodeUB)`. -/
def precondCheck8Nat (s gNum gDen nodeUB : Nat) : Bool :=
  let pref : Nat := 2981 * ((s * (s + 1)) / 2)
  let tc : Nat := r8Num 0
  let scale : Nat := 1000000 ^ (s - 1)
  (List.range s).all fun m =>
    let prodN : Nat := ((List.range m).map (fun i => r8Num (i + 1))).foldl (· * ·) 1
    let b1 : Bool := decide (pref * tc ^ (s - 1 - m) * prodN ≤ nodeUB * scale)
    let q : Nat := ((s - 1 - m) * (s - m)) / 2
    let b2 : Bool := decide ((pref * tc ^ (s - 1) * gNum ^ s) ^ 2 * 50 ^ q ≤
      nodeUB ^ 2 * scale ^ 2 * gDen ^ (2 * s) * 37 ^ q)
    b1 || b2

private lemma foldl_mul_eq_prod_Icc_nat (f : Nat → Nat) :
    ∀ m, ((List.range m).map (fun i => f (i + 1))).foldl (· * ·) 1 = ∏ k ∈ Finset.Icc 1 m, f k
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.foldl_append, foldl_mul_eq_prod_Icc_nat f m]
    simp [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]

/-- One-line `c = 8` `ChernoffProfile` constructor verified purely by fast `Nat` `decide`! -/
noncomputable def mkPrecondProfile8 {s : Nat} (hs : 2 ≤ s) (hs64 : s ≤ 64)
    {gsRatio : Nat → ℝ}
    (hpos : ∀ u < s, 0 < gsRatio u)
    (hr0 : gsRatio 0 = 1)
    (hlll : ∀ u < s - 1, ((37 : ℝ) / 50) * gsRatio u ≤ gsRatio (u + 1))
    (htrim : gsRatio (s - 1) ≤ 1)
    {gNum gDen : Nat} (hgNum : 0 < gNum) (hgDen : 0 < gDen)
    (hherm : (1 : ℝ) ≤ (((gNum : Rat) / (gDen : Rat) : Rat) : ℝ) ^ (2 * s) * ∏ u ∈ Finset.range s, gsRatio u)
    (nodeUB : Nat)
    (hchk : precondCheck8Nat s gNum gDen nodeUB = true) :
    ChernoffProfile s gsRatio :=
  mkPrecondProfile hs hpos hr0 hlll htrim
    (Gamma := (gNum : Rat) / (gDen : Rat)) (by positivity) hherm
    (c := 8) (expHi := 2981) (tcHi := r8Rat 0)
    (by norm_num) (by simpa only [Rat.cast_ofNat] using exp8_le)
    (by simpa only [Rat.cast_ofNat] using theta3_8_le)
    r8Rat r8Rat_nonneg
    (fun k _ hks => by simpa only [Rat.cast_ofNat] using theta3_c8_le (by omega : k ≤ 72))
    nodeUB
    (fun m hm => by
      have hm' := List.all_eq_true.mp hchk m (List.mem_range.mpr hm)
      simp only [Bool.or_eq_true] at hm'
      have heven : 2 ∣ s * (s + 1) := Nat.even_mul_succ_self s |>.two_dvd
      have hhalf : (((s * (s + 1) : Nat) : Rat) / 2) = (((s * (s + 1)) / 2 : Nat) : Rat) := by
        have hmul := Nat.mul_div_cancel' heven
        have hcast : (2 : Rat) * (((s * (s + 1)) / 2 : Nat) : Rat) = ((s * (s + 1) : Nat) : Rat) := by
          exact_mod_cast hmul
        linarith
      rw [hhalf]
      rcases hm' with h1 | h2
      · left
        have h1N := of_decide_eq_true h1
        rw [foldl_mul_eq_prod_Icc_nat] at h1N
        have h1Q : ((2981 * ((s * (s + 1)) / 2) * r8Num 0 ^ (s - 1 - m) *
            ∏ k ∈ Finset.Icc 1 m, r8Num k : Nat) : Rat) ≤
            ((nodeUB * 1000000 ^ (s - 1) : Nat) : Rat) := by exact_mod_cast h1N
        have hprod_rat : ∏ k ∈ Finset.Icc 1 m, r8Rat k =
            ((∏ k ∈ Finset.Icc 1 m, r8Num k : Nat) : Rat) / (1000000 : Rat) ^ m := by
          unfold r8Rat
          rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc]
          simp only [Nat.cast_prod, Nat.add_sub_cancel]
        rw [hprod_rat, show r8Rat 0 = (r8Num 0 : Rat) / 1000000 from rfl, div_pow]
        have hpow_m : (1000000 : Rat) ^ (s - 1 - m) * (1000000 : Rat) ^ m = (1000000 : Rat) ^ (s - 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hsc_pos : (0 : Rat) < (1000000 : Rat) ^ (s - 1) := by positivity
        have hdiv := div_le_div_of_nonneg_right h1Q hsc_pos.le
        push_cast at hdiv
        have hmul_eq : (2981 : Rat) * (((s * (s + 1)) / 2 : Nat) : Rat) *
            ((r8Num 0 : Rat) ^ (s - 1 - m) / (1000000 : Rat) ^ (s - 1 - m)) *
            ((∏ k ∈ Finset.Icc 1 m, (r8Num k : Rat)) / (1000000 : Rat) ^ m) =
            (2981 * (((s * (s + 1)) / 2 : Nat) : Rat) * (r8Num 0 : Rat) ^ (s - 1 - m) *
              ∏ k ∈ Finset.Icc 1 m, (r8Num k : Rat)) / (1000000 : Rat) ^ (s - 1) := by
          rw [← hpow_m]; ring
        have hrhs_eq : ((nodeUB : Rat) * (1000000 : Rat) ^ (s - 1)) / (1000000 : Rat) ^ (s - 1) =
            (nodeUB : Rat) := mul_div_cancel_right₀ _ hsc_pos.ne'
        rw [Nat.cast_prod, hmul_eq]; linarith
      · right
        have h2N := of_decide_eq_true h2
        let q : Nat := ((s - 1 - m) * (s - m)) / 2
        have h2Q : (((2981 * ((s * (s + 1)) / 2) * r8Num 0 ^ (s - 1) * gNum ^ s) ^ 2 * 50 ^ q : Nat) : Rat) ≤
            ((nodeUB ^ 2 * (1000000 ^ (s - 1)) ^ 2 * gDen ^ (2 * s) * 37 ^ q : Nat) : Rat) := by
          exact_mod_cast h2N
        have hden_pos : (0 : Rat) < ((1000000 : Rat) ^ (s - 1)) ^ 2 * (gDen : Rat) ^ (2 * s) * (37 : Rat) ^ q := by
          positivity
        have hdiv := div_le_div_of_nonneg_right h2Q hden_pos.le
        push_cast at hdiv
        rw [show r8Rat 0 = (r8Num 0 : Rat) / 1000000 from rfl, div_pow, div_pow, div_pow]
        have hgden2 : ((gDen : Rat) ^ s) ^ 2 = (gDen : Rat) ^ (2 * s) := by
          rw [← pow_mul, mul_comm]
        have hlhs_eq :
            ((2981 : Rat) * (((s * (s + 1)) / 2 : Nat) : Rat) *
              ((r8Num 0 : Rat) ^ (s - 1) / (1000000 : Rat) ^ (s - 1)) *
              ((gNum : Rat) ^ s / (gDen : Rat) ^ s)) ^ 2 * ((50 : Rat) ^ q / (37 : Rat) ^ q) =
            ((2981 * (((s * (s + 1)) / 2 : Nat) : Rat) * (r8Num 0 : Rat) ^ (s - 1) * (gNum : Rat) ^ s) ^ 2 *
              (50 : Rat) ^ q) /
              (((1000000 : Rat) ^ (s - 1)) ^ 2 * (gDen : Rat) ^ (2 * s) * (37 : Rat) ^ q) := by
          rw [← hgden2]; ring
        have hrhs_eq :
            ((nodeUB : Rat) ^ 2 * ((1000000 : Rat) ^ (s - 1)) ^ 2 * (gDen : Rat) ^ (2 * s) * (37 : Rat) ^ q) /
              (((1000000 : Rat) ^ (s - 1)) ^ 2 * (gDen : Rat) ^ (2 * s) * (37 : Rat) ^ q) =
            (nodeUB : Rat) ^ 2 := by
          have hne : ((1000000 : Rat) ^ (s - 1)) ^ 2 * (gDen : Rat) ^ (2 * s) * (37 : Rat) ^ q ≠ 0 := hden_pos.ne'
          field_simp [hne]
        rw [hlhs_eq]; linarith)

#print axioms balanced_lll_hermite_trim_prod_le
#print axioms theta3_c8_le
#print axioms mkPrecondProfile8

/-! ## Section 7: 3-Set Poisson-Ball + Telescoping `chernoffSR` (`s ≤ 72`, ~`-25` bits!) -/

theorem theta3_mul_exp_neg_le_dual {c2 tau y : ℝ} (hc2 : 0 < c2) (htau : 0 < tau)
    (hle : c2 * Real.exp (-y) ≤ tau) :
    theta3 (c2 * Real.exp (-y)) ≤
      Real.sqrt (Real.pi / c2) * theta3 (Real.pi ^ 2 / tau) * Real.exp (y / 2) := by
  set a : ℝ := c2 * Real.exp (-y)
  have ha : 0 < a := mul_pos hc2 (Real.exp_pos _)
  have hdual_a := theta3_eq_dual ha
  have hpi_le : Real.pi ^ 2 / tau ≤ Real.pi ^ 2 / a :=
    div_le_div_of_nonneg_left (sq_nonneg Real.pi) ha hle
  have hth_le : theta3 (Real.pi ^ 2 / a) ≤ theta3 (Real.pi ^ 2 / tau) :=
    theta3_antitone (div_pos (sq_pos_of_pos Real.pi_pos) htau) hpi_le
  have hsqrt_eq : Real.sqrt (Real.pi / a) = Real.sqrt (Real.pi / c2) * Real.exp (y / 2) := by
    have hdiv : Real.pi / a = (Real.pi / c2) * (Real.exp (y / 2)) ^ 2 := by
      dsimp [a]
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (y / 2) = y by ring, Real.exp_neg]
      field_simp [hc2.ne', (Real.exp_pos y).ne']
    rw [hdiv, Real.sqrt_mul (div_pos Real.pi_pos hc2).le, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hdual_a, hsqrt_eq]
  have hnn : 0 ≤ Real.sqrt (Real.pi / c2) * Real.exp (y / 2) := by positivity
  calc
    Real.sqrt (Real.pi / c2) * Real.exp (y / 2) * theta3 (Real.pi ^ 2 / a)
        ≤ Real.sqrt (Real.pi / c2) * Real.exp (y / 2) * theta3 (Real.pi ^ 2 / tau) :=
      mul_le_mul_of_nonneg_left hth_le hnn
    _ = Real.sqrt (Real.pi / c2) * theta3 (Real.pi ^ 2 / tau) * Real.exp (y / 2) := by ring

noncomputable def nonposCard (y : Nat → ℝ) (s : Nat) : Nat :=
  letI := Classical.decPred (fun j => y j ≤ 0)
  ((Finset.Ico 1 s).filter (fun j => y j ≤ 0)).card

private theorem nonposCard_lt {y : Nat → ℝ} {s : Nat} (hs : 1 ≤ s) : nonposCard y s < s := by
  classical
  unfold nonposCard
  have hle : ((Finset.Ico 1 s).filter (fun j => y j ≤ 0)).card ≤ (Finset.Ico 1 s).card :=
    Finset.card_filter_le _ _
  have hcard : (Finset.Ico 1 s).card = s - 1 := by simp
  omega

/-- Forward-run product bound parameterized explicitly by `mC = nonposCard y s` for ANY `c1 > 0`. -/
theorem forward_run_prod_le_mC {s : Nat} (hs : 2 ≤ s)
    {c1 α : ℝ} (hc1 : 0 < c1) (hα : 0 < α) {y : Nat → ℝ}
    (hy0 : y 0 = 0) (hstep : ∀ i < s - 1, y (i + 1) ≤ y i + α) :
    let mC := nonposCard y s
    ∏ j ∈ Finset.Ico 1 s, theta3 (c1 * Real.exp (-y j)) ≤
      (theta3 c1) ^ mC * ∏ k ∈ Finset.Icc 1 (s - 1 - mC), theta3 (c1 * Real.exp (-(k : ℝ) * α)) := by
  classical
  dsimp only
  let I := Finset.Ico 1 s
  let P := I.filter (fun j => 0 < y j)
  let C := I.filter (fun j => y j ≤ 0)
  have hI_card : I.card = s - 1 := by simp [I]
  have hPC_disj : Disjoint P C := Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt_of_ge h2 h1
  have hPC_union : P ∪ C = I := by
    ext j; simp only [P, C, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hj; rcases lt_or_ge 0 (y j) with h | h
      · exact Or.inl ⟨hj, h⟩
      · exact Or.inr ⟨hj, h⟩
  have hmC_eq : nonposCard y s = C.card := by
    unfold nonposCard; congr 1
  have hcard_sum : P.card + C.card = s - 1 := by
    rw [← Finset.card_union_of_disjoint hPC_disj, hPC_union, hI_card]
  have hP_card : P.card = s - 1 - nonposCard y s := by omega
  have hsplit : ∏ j ∈ I, theta3 (c1 * Real.exp (-y j)) =
      (∏ j ∈ C, theta3 (c1 * Real.exp (-y j))) * (∏ j ∈ P, theta3 (c1 * Real.exp (-y j))) := by
    rw [← hPC_union, Finset.prod_union hPC_disj, mul_comm]
  rw [hsplit]
  have hC_le : ∏ j ∈ C, theta3 (c1 * Real.exp (-y j)) ≤ (theta3 c1) ^ nonposCard y s := by
    calc ∏ j ∈ C, theta3 (c1 * Real.exp (-y j))
        ≤ ∏ _j ∈ C, theta3 c1 := by
          refine finset_prod_le_prod _ (fun j _ => (theta3_pos (mul_pos hc1 (Real.exp_pos _))).le) fun j hj => ?_
          exact theta3_mul_exp_neg_le_of_nonpos hc1 (Finset.mem_filter.mp hj).2
      _ = (theta3 c1) ^ C.card := Finset.prod_const _
      _ = (theta3 c1) ^ nonposCard y s := by rw [hmC_eq]
  have hP_le : ∏ j ∈ P, theta3 (c1 * Real.exp (-y j)) ≤
      ∏ k ∈ Finset.Icc 1 (s - 1 - nonposCard y s), theta3 (c1 * Real.exp (-(k : ℝ) * α)) := by
    have himg : ∀ j ∈ P, posCnt y j ∈ Finset.Icc 1 P.card := by
      intro j hj
      have hjI : j ∈ I := (Finset.mem_filter.mp hj).1
      have hjP : 0 < y j := (Finset.mem_filter.mp hj).2
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjI).1
      have hjs : j < s := (Finset.mem_Ico.mp hjI).2
      have hge1 : 1 ≤ posCnt y j := by
        unfold posCnt
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, le_rfl⟩, hjP⟩⟩
      have hle_m : posCnt y j ≤ P.card := by
        dsimp [P, I]; unfold posCnt
        refine Finset.card_le_card (Finset.filter_subset_filter _ fun i hi => ?_)
        have hi' := Finset.mem_Icc.mp hi
        exact Finset.mem_Ico.mpr ⟨hi'.1, by omega⟩
      exact Finset.mem_Icc.mpr ⟨hge1, hle_m⟩
    have hinj : Set.InjOn (posCnt y) (P : Set Nat) := by
      intro a ha b hb hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := posCnt_strict_on_pos hlt (Finset.mem_filter.mp hb).2; omega
      · have := posCnt_strict_on_pos hgt (Finset.mem_filter.mp ha).2; omega
    have hbij : P.image (posCnt y) = Finset.Icc 1 P.card := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr himg) ?_
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
    calc ∏ j ∈ P, theta3 (c1 * Real.exp (-y j))
        ≤ ∏ j ∈ P, theta3 (c1 * Real.exp (-((posCnt y j : ℝ) * α))) := by
          refine finset_prod_le_prod _ (fun j _ => (theta3_pos (mul_pos hc1 (Real.exp_pos _))).le) fun j hj => ?_
          have hjs : j < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
          have hy_le := y_le_posCnt_mul hα hy0.le hstep j hjs
          apply theta3_antitone (mul_pos hc1 (Real.exp_pos _))
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc1.le
      _ = ∏ k ∈ P.image (posCnt y), theta3 (c1 * Real.exp (-(k : ℝ) * α)) := by
          rw [Finset.prod_image hinj]
          refine Finset.prod_congr rfl fun j _ => by rw [neg_mul]
      _ = ∏ k ∈ Finset.Icc 1 (s - 1 - nonposCard y s), theta3 (c1 * Real.exp (-(k : ℝ) * α)) := by
          rw [hbij, hP_card]
  exact mul_le_mul hC_le hP_le (Finset.prod_nonneg fun _ _ => (theta3_pos (mul_pos hc1 (Real.exp_pos _))).le)
    (pow_nonneg (theta3_pos hc1).le _)

/-- **3-Set Poisson-Ball Master Product Theorem**:
Partitions `Ico 1 s` into `C = {y ≤ 0}` (`|C| = mC = nonposCard y s`), `B = {0 < y ≤ T}` (`|B| = mB`),
and `A = {T < y}` (`|A| = mA`) at threshold `T = log(c2 / tau) > 0`, proving BOTH:
1. Shifted forward-run bound (`posCnt (fun j => y j - T)` on `A`),
2. Poisson-dual bound on `A` (`sqrt(π/c2) · θ₃(π²/tau)` per index) + backward `nonposCnt` on `C`! -/
theorem three_set_poisson_ball_prod_le {s : Nat} (hs : 2 ≤ s)
    {c2 tau α B_sum : ℝ} (hc2 : 0 < c2) (htau : 0 < tau) (htau_lt : tau < c2) (hα : 0 < α)
    {y : Nat → ℝ} (hy0 : y 0 = 0) (hstep : ∀ i < s - 1, y (i + 1) ≤ y i + α)
    (htrim : 0 ≤ y (s - 1)) (hherm : ∑ i ∈ Finset.range s, y i ≤ B_sum) :
    let mC := nonposCard y s
    ∃ mB mA : Nat, mC + mB + mA = s - 1 ∧
      (∏ j ∈ Finset.Ico 1 s, theta3 (c2 * Real.exp (-y j)) ≤
        (theta3 c2) ^ mC * (theta3 tau) ^ mB *
          ∏ k ∈ Finset.Icc 1 mA, theta3 (tau * Real.exp (-(k : ℝ) * α))) ∧
      (∏ j ∈ Finset.Ico 1 s, theta3 (c2 * Real.exp (-y j)) ≤
        (theta3 c2) ^ mC * (theta3 tau) ^ mB *
          (Real.sqrt (Real.pi / c2) * theta3 (Real.pi ^ 2 / tau)) ^ mA *
          Real.exp (B_sum / 2 + (((mC * (mC + 1)) / 2 : Nat) : ℝ) * α / 2)) := by
  classical
  dsimp only
  let T : ℝ := Real.log (c2 / tau)
  have hT_pos : 0 < T := Real.log_pos ((one_lt_div htau).mpr htau_lt)
  have hexp_negT : c2 * Real.exp (-T) = tau := by
    dsimp only [T]
    rw [Real.exp_neg, Real.exp_log (div_pos hc2 htau)]
    field_simp [hc2.ne', htau.ne']
  let I := Finset.Ico 1 s
  let C := I.filter (fun j => y j ≤ 0)
  let B := I.filter (fun j => 0 < y j ∧ y j ≤ T)
  let A := I.filter (fun j => T < y j)
  have hmC_eq : nonposCard y s = C.card := by unfold nonposCard; congr 1
  have hCB_disj : Disjoint C B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt_of_ge h1 h2.1
  have hCA_disj : Disjoint C A := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
  have hBA_disj : Disjoint B A := Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt_of_ge h1.2 h2
  have hC_BA_disj : Disjoint C (B ∪ A) := Finset.disjoint_union_right.mpr ⟨hCB_disj, hCA_disj⟩
  have hCBA_union : C ∪ (B ∪ A) = I := by
    ext j; simp only [C, B, A, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hj
      by_cases h1 : y j ≤ 0
      · exact Or.inl ⟨hj, h1⟩
      · by_cases h2 : y j ≤ T
        · exact Or.inr (Or.inl ⟨hj, not_le.mp h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hj, not_le.mp h2⟩)
  have hcard_sum : nonposCard y s + B.card + A.card = s - 1 := by
    rw [hmC_eq, add_assoc, ← Finset.card_union_of_disjoint hBA_disj,
      ← Finset.card_union_of_disjoint hC_BA_disj, hCBA_union]; simp [I]
  have hsplit : ∏ j ∈ I, theta3 (c2 * Real.exp (-y j)) =
      (∏ j ∈ C, theta3 (c2 * Real.exp (-y j))) *
        ((∏ j ∈ B, theta3 (c2 * Real.exp (-y j))) * (∏ j ∈ A, theta3 (c2 * Real.exp (-y j)))) := by
    rw [← hCBA_union, Finset.prod_union hC_BA_disj, Finset.prod_union hBA_disj]
  have hC_le : ∏ j ∈ C, theta3 (c2 * Real.exp (-y j)) ≤ (theta3 c2) ^ nonposCard y s := by
    calc ∏ j ∈ C, theta3 (c2 * Real.exp (-y j))
        ≤ ∏ _j ∈ C, theta3 c2 := by
          refine finset_prod_le_prod _ (fun j _ => (theta3_pos (mul_pos hc2 (Real.exp_pos _))).le) fun j hj => ?_
          exact theta3_mul_exp_neg_le_of_nonpos hc2 (Finset.mem_filter.mp hj).2
      _ = (theta3 c2) ^ C.card := Finset.prod_const _
      _ = (theta3 c2) ^ nonposCard y s := by rw [hmC_eq]
  have hB_le : ∏ j ∈ B, theta3 (c2 * Real.exp (-y j)) ≤ (theta3 tau) ^ B.card := by
    calc ∏ j ∈ B, theta3 (c2 * Real.exp (-y j))
        ≤ ∏ _j ∈ B, theta3 tau := by
          refine finset_prod_le_prod _ (fun j _ => (theta3_pos (mul_pos hc2 (Real.exp_pos _))).le) fun j hj => ?_
          have hjT : y j ≤ T := (Finset.mem_filter.mp hj).2.2
          apply theta3_antitone htau
          rw [← hexp_negT]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc2.le
      _ = (theta3 tau) ^ B.card := Finset.prod_const _
  have hCB_le : (∏ j ∈ C, theta3 (c2 * Real.exp (-y j))) * (∏ j ∈ B, theta3 (c2 * Real.exp (-y j))) ≤
      (theta3 c2) ^ nonposCard y s * (theta3 tau) ^ B.card :=
    mul_le_mul hC_le hB_le (Finset.prod_nonneg fun _ _ => (theta3_pos (mul_pos hc2 (Real.exp_pos _))).le)
      (pow_nonneg (theta3_pos hc2).le _)
  refine ⟨B.card, A.card, hcard_sum, ?_, ?_⟩
  · -- Bound 2A: shifted forward run `z j = y j - T` on `A`
    let z : Nat → ℝ := fun j => y j - T
    have hz0 : z 0 ≤ 0 := by dsimp [z]; linarith
    have hz_step : ∀ i < s - 1, z (i + 1) ≤ z i + α := fun i hi => by
      dsimp [z]; linarith [hstep i hi]
    have hA_eq : A = I.filter (fun j => 0 < z j) := by
      ext j; simp only [A, z, Finset.mem_filter, sub_pos]
    have himg : ∀ j ∈ A, posCnt z j ∈ Finset.Icc 1 A.card := by
      intro j hj
      have hjI : j ∈ I := (Finset.mem_filter.mp hj).1
      have hjA : 0 < z j := by dsimp [z]; linarith [(Finset.mem_filter.mp hj).2]
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjI).1
      have hjs : j < s := (Finset.mem_Ico.mp hjI).2
      have hge1 : 1 ≤ posCnt z j := by
        unfold posCnt
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, le_rfl⟩, hjA⟩⟩
      have hle_m : posCnt z j ≤ A.card := by
        rw [hA_eq]; dsimp [I]; unfold posCnt
        refine Finset.card_le_card (Finset.filter_subset_filter _ fun i hi => ?_)
        have hi' := Finset.mem_Icc.mp hi
        exact Finset.mem_Ico.mpr ⟨hi'.1, by omega⟩
      exact Finset.mem_Icc.mpr ⟨hge1, hle_m⟩
    have hinj : Set.InjOn (posCnt z) (A : Set Nat) := by
      intro a ha b hb hab
      by_contra hne
      have ha' : 0 < z a := by dsimp [z]; linarith [(Finset.mem_filter.mp ha).2]
      have hb' : 0 < z b := by dsimp [z]; linarith [(Finset.mem_filter.mp hb).2]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := posCnt_strict_on_pos hlt hb'; omega
      · have := posCnt_strict_on_pos hgt ha'; omega
    have hbij : A.image (posCnt z) = Finset.Icc 1 A.card := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr himg) ?_
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
    have hA_le : ∏ j ∈ A, theta3 (c2 * Real.exp (-y j)) ≤
        ∏ k ∈ Finset.Icc 1 A.card, theta3 (tau * Real.exp (-(k : ℝ) * α)) := by
      calc ∏ j ∈ A, theta3 (c2 * Real.exp (-y j))
          ≤ ∏ j ∈ A, theta3 (tau * Real.exp (-((posCnt z j : ℝ) * α))) := by
            refine finset_prod_le_prod _ (fun j _ => (theta3_pos (mul_pos hc2 (Real.exp_pos _))).le) fun j hj => ?_
            have hjs : j < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
            have hz_le := y_le_posCnt_mul hα hz0 hz_step j hjs
            have hy_le : y j ≤ T + (posCnt z j : ℝ) * α := by dsimp [z] at hz_le; linarith
            apply theta3_antitone (mul_pos htau (Real.exp_pos _))
            rw [← hexp_negT, mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc2.le
        _ = ∏ k ∈ A.image (posCnt z), theta3 (tau * Real.exp (-(k : ℝ) * α)) := by
            rw [Finset.prod_image hinj]
            refine Finset.prod_congr rfl fun j _ => by rw [neg_mul]
        _ = ∏ k ∈ Finset.Icc 1 A.card, theta3 (tau * Real.exp (-(k : ℝ) * α)) := by rw [hbij]
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul hCB_le hA_le
      (Finset.prod_nonneg fun _ _ => (theta3_pos (mul_pos hc2 (Real.exp_pos _))).le)
      (mul_nonneg (pow_nonneg (theta3_pos hc2).le _) (pow_nonneg (theta3_pos htau).le _))
  · -- Bound 2B: Poisson dual on `A` + backward `nonposCnt` on `C` + drop `∑_{j ∈ B} y j ≥ 0`
    let dfac : ℝ := Real.sqrt (Real.pi / c2) * theta3 (Real.pi ^ 2 / tau)
    have hA_le : ∏ j ∈ A, theta3 (c2 * Real.exp (-y j)) ≤
        dfac ^ A.card * Real.exp ((∑ j ∈ A, y j) / 2) := by
      calc ∏ j ∈ A, theta3 (c2 * Real.exp (-y j))
          ≤ ∏ j ∈ A, (dfac * Real.exp (y j / 2)) := by
            refine finset_prod_le_prod _ (fun j _ => (theta3_pos (mul_pos hc2 (Real.exp_pos _))).le) fun j hj => ?_
            have hjT : T < y j := (Finset.mem_filter.mp hj).2
            have hle_tau : c2 * Real.exp (-y j) ≤ tau := by
              rw [← hexp_negT]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc2.le
            exact theta3_mul_exp_neg_le_dual hc2 htau hle_tau
        _ = (∏ _j ∈ A, dfac) * (∏ j ∈ A, Real.exp (y j / 2)) := Finset.prod_mul_distrib
        _ = dfac ^ A.card * Real.exp (∑ j ∈ A, (y j / 2)) := by rw [Finset.prod_const, Real.exp_sum]
        _ = dfac ^ A.card * Real.exp ((∑ j ∈ A, y j) / 2) := by rw [← Finset.sum_div]
    -- Bound `∑_{j ∈ C} (-y j) ≤ ((mC * (mC + 1)) / 2) * α` via `nonposCnt`
    have hC_sum : ∑ j ∈ C, (-y j) ≤ (((nonposCard y s * (nonposCard y s + 1)) / 2 : Nat) : ℝ) * α := by
      have himg : ∀ j ∈ C, nonposCnt y s j ∈ Finset.Icc 1 C.card := by
        intro j hj
        have hjI : j ∈ I := (Finset.mem_filter.mp hj).1
        have hjC : y j ≤ 0 := (Finset.mem_filter.mp hj).2
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hjI).1
        have hjs : j < s := (Finset.mem_Ico.mp hjI).2
        have hge1 : 1 ≤ nonposCnt y s j := by
          unfold nonposCnt
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hjs⟩, hjC⟩⟩
        have hle_C : nonposCnt y s j ≤ C.card := by
          dsimp [C, I]; unfold nonposCnt
          refine Finset.card_le_card fun i hi => ?_
          have hi' := Finset.mem_filter.mp hi
          have hico := Finset.mem_Ico.mp hi'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hico.2⟩, hi'.2⟩
        exact Finset.mem_Icc.mpr ⟨hge1, hle_C⟩
      have hinj : Set.InjOn (nonposCnt y s) (C : Set Nat) := by
        intro a ha b hb hab
        by_contra hne
        have has : a < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
        have hbs : b < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
        have haC : y a ≤ 0 := (Finset.mem_filter.mp ha).2
        have hbC : y b ≤ 0 := (Finset.mem_filter.mp hb).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := nonposCnt_strict_on_nonpos hlt has haC; omega
        · have := nonposCnt_strict_on_nonpos hgt hbs hbC; omega
      have hbij : C.image (nonposCnt y s) = Finset.Icc 1 C.card := by
        refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr himg) ?_
        rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
      have heven : 2 ∣ C.card * (C.card + 1) := Nat.even_mul_succ_self C.card |>.two_dvd
      have hdiv_cast : (((C.card * (C.card + 1)) / 2 : Nat) : ℝ) = ((C.card * (C.card + 1) : Nat) : ℝ) / 2 := by
        have hmul := Nat.mul_div_cancel' heven
        have hcast : (2 : ℝ) * (((C.card * (C.card + 1)) / 2 : Nat) : ℝ) = ((C.card * (C.card + 1) : Nat) : ℝ) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_inj (R := ℝ)).mpr hmul
        linarith
      calc ∑ j ∈ C, (-y j)
          ≤ ∑ j ∈ C, (nonposCnt y s j : ℝ) * α := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjs : j < s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
            have h := neg_y_le_nonposCnt_mul (by omega) hα htrim hstep (s - 1 - j) (by omega)
            rwa [show s - 1 - (s - 1 - j) = j by omega] at h
        _ = (∑ j ∈ C, (nonposCnt y s j : ℝ)) * α := by rw [Finset.sum_mul]
        _ = (∑ k ∈ C.image (nonposCnt y s), (k : ℝ)) * α := by rw [Finset.sum_image hinj]
        _ = (∑ k ∈ Finset.Icc 1 C.card, (k : ℝ)) * α := by rw [hbij]
        _ = (((C.card * (C.card + 1) : Nat) : ℝ) / 2) * α := by rw [sum_Icc_nat]
        _ = (((nonposCard y s * (nonposCard y s + 1)) / 2 : Nat) : ℝ) * α := by rw [hmC_eq, hdiv_cast]
    have hB_sum_nn : 0 ≤ ∑ j ∈ B, y j :=
      Finset.sum_nonneg fun j hj => (Finset.mem_filter.mp hj).2.1.le
    have hsum_all : ∑ i ∈ Finset.range s, y i =
        (∑ j ∈ A, y j) + (∑ j ∈ B, y j) - (∑ j ∈ C, (-y j)) := by
      have hrange : Finset.range s = insert 0 I := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, I, Finset.mem_Ico]; omega
      have h0not : 0 ∉ I := by simp [I]
      rw [hrange, Finset.sum_insert h0not, hy0, zero_add, ← hCBA_union,
        Finset.sum_union hC_BA_disj, Finset.sum_union hBA_disj, Finset.sum_neg_distrib]
      ring
    have hA_sum : ∑ j ∈ A, y j ≤ B_sum + (((nonposCard y s * (nonposCard y s + 1)) / 2 : Nat) : ℝ) * α := by
      linarith
    have hexp_le : Real.exp ((∑ j ∈ A, y j) / 2) ≤
        Real.exp (B_sum / 2 + (((nonposCard y s * (nonposCard y s + 1)) / 2 : Nat) : ℝ) * α / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hA_le2 : ∏ j ∈ A, theta3 (c2 * Real.exp (-y j)) ≤
        dfac ^ A.card *
          Real.exp (B_sum / 2 + (((nonposCard y s * (nonposCard y s + 1)) / 2 : Nat) : ℝ) * α / 2) :=
      hA_le.trans (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (theta3_pos (div_pos (sq_pos_of_pos Real.pi_pos) htau)).le) _))
    rw [hsplit, ← mul_assoc]
    calc (∏ j ∈ C, theta3 (c2 * Real.exp (-y j))) * (∏ j ∈ B, theta3 (c2 * Real.exp (-y j))) *
          (∏ j ∈ A, theta3 (c2 * Real.exp (-y j)))
        ≤ ((theta3 c2) ^ nonposCard y s * (theta3 tau) ^ B.card) *
          (dfac ^ A.card *
            Real.exp (B_sum / 2 + (((nonposCard y s * (nonposCard y s + 1)) / 2 : Nat) : ℝ) * α / 2)) :=
          mul_le_mul hCB_le hA_le2
            (Finset.prod_nonneg fun _ _ => (theta3_pos (mul_pos hc2 (Real.exp_pos _))).le)
            (mul_nonneg (pow_nonneg (theta3_pos hc2).le _) (pow_nonneg (theta3_pos htau).le _))
      _ = (theta3 c2) ^ nonposCard y s * (theta3 tau) ^ B.card * dfac ^ A.card *
            Real.exp (B_sum / 2 + (((nonposCard y s * (nonposCard y s + 1)) / 2 : Nat) : ℝ) * α / 2) := by ring

/-! ### Certified `c = 20` & `tau = 5/2` Tables (`u = 0..72`) and `c2` Scalars -/

def r20Num : Nat → Nat
  | 0 => 1000001 | 1 => 1000002 | 2 => 1000045 | 3 => 1000650 | 4 => 1005075
  | 5 => 1024021 | 6 => 1077944 | 7 => 1176987 | 8 => 1332898 | 9 => 1538398
  | 10 => 1786272 | 11 => 2076289 | 12 => 2413626 | 13 => 2805783 | 14 => 3261656
  | 15 => 3791598 | 16 => 4407642 | 17 => 5123780 | 18 => 5956273 | 19 => 6924026
  | 20 => 8049017 | 21 => 9356792 | 22 => 10877050 | 23 => 12644313 | 24 => 14698715
  | 25 => 17086909 | 26 => 19863128 | 27 => 23090417 | 28 => 26842064 | 29 => 31203266
  | 30 => 36273060 | 31 => 42166576 | 32 => 49017648 | 33 => 56981858 | 34 => 66240064
  | 35 => 77002511 | 36 => 89513600 | 37 => 104057447 | 38 => 120964324 | 39 => 140618171
  | 40 => 163465302 | 41 => 190024554 | 42 => 220899057 | 43 => 256789938 | 44 => 298512239
  | 45 => 347013430 | 46 => 403394918 | 47 => 468937066 | 48 => 545128268 | 49 => 633698738
  | 50 => 736659820 | 51 => 856349646 | 52 => 995486243 | 53 => 1157229252 | 54 => 1345251679
  | 55 => 1563823312 | 56 => 1817907674 | 57 => 2113274746 | 58 => 2456631992 | 59 => 2855776682
  | 60 => 3319772961 | 61 => 3859157679 | 62 => 4486179677 | 63 => 5215077945 | 64 => 6062404969
  | 65 => 7047402628 | 66 => 8192439147 | 67 => 9523517064 | 68 => 11070863712 | 69 => 12869617654
  | 70 => 14960626638 | 71 => 17391375207 | 72 => 20217063023
  | _ => 0

private def q20Num : Nat → Nat
  | 13 => 2805782 | 14 => 3261655 | 15 => 3791597 | 16 => 4407641 | 17 => 5123779
  | 18 => 5956272 | 19 => 6924025 | 20 => 8049016 | 21 => 9356791 | 22 => 10877049
  | 23 => 12644312 | 24 => 14698714 | 25 => 17086908 | 26 => 19863127 | 27 => 23090416
  | 28 => 26842063 | 29 => 31203265 | 30 => 36273058 | 31 => 42166574 | 32 => 49017646
  | 33 => 56981856 | 34 => 66240062 | 35 => 77002508 | 36 => 89513597 | 37 => 104057443
  | 38 => 120964320 | 39 => 140618166 | 40 => 163465297 | 41 => 190024548 | 42 => 220899050
  | 43 => 256789930 | 44 => 298512230 | 45 => 347013419 | 46 => 403394906 | 47 => 468937052
  | 48 => 545128251 | 49 => 633698719 | 50 => 736659798 | 51 => 856349620 | 52 => 995486213
  | 53 => 1157229217 | 54 => 1345251639 | 55 => 1563823266 | 56 => 1817907620 | 57 => 2113274683
  | 58 => 2456631919 | 59 => 2855776598 | 60 => 3319772863 | 61 => 3859157565 | 62 => 4486179545
  | 63 => 5215077791 | 64 => 6062404790 | 65 => 7047402420 | 66 => 8192438906 | 67 => 9523516783
  | 68 => 11070863386 | 69 => 12869617275 | 70 => 14960626197 | 71 => 17391374695 | 72 => 20217062428
  | _ => 0

private def r20TailCheck (u : Nat) : Bool :=
  if u < 13 then true
  else
    let q := q20Num u
    let r := r20Num u
    decide (3141593 * 1000000 * 1000000 * 50 ^ u ≤ 1000000 * 20 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 20 * 37 ^ u ≤ 98696 * 50 ^ u ∧
      q * 34000001 ≤ r * 34000000)

private theorem r20TailCheck_all : (List.range 73).all r20TailCheck = true := by decide

theorem theta3_c20_le {u : Nat} (hu : u ≤ 72) :
    theta3 ((20 : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r20Num u : Rat) / 1000000 : Rat) : ℝ) := by
  by_cases h13 : u < 13
  · have h20 : (20 : ℝ) = ((20 : Rat) : ℝ) := by norm_num
    rw [h20]
    interval_cases u
    · simpa [r20Num] using theta3_le_rat_large (c := 20) (aLo := 20) (r := 1000001 / 1000000) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · simpa [r20Num] using theta3_le_rat_large (c := 20) (aLo := 74 / 5) (r := 1000002 / 1000000) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · simpa [r20Num] using theta3_le_rat_large (c := 20) (aLo := 1369 / 125) (r := 1000045 / 1000000) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · simpa [r20Num] using theta3_le_rat_large (c := 20) (aLo := 1013 / 125) (r := 1000650 / 1000000) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · simpa [r20Num] using theta3_le_rat_large (c := 20) (aLo := 5997 / 1000) (r := 1005075 / 1000000) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · simpa [r20Num] using theta3_le_rat_large (c := 20) (aLo := 2219 / 500) (r := 1024021 / 1000000) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · simpa [r20Num] using theta3_le_rat_large (c := 20) (aLo := 821 / 250) (r := 1077944 / 1000000) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
    · simpa [r20Num] using theta3_le_rat_small (c := 20) (yLo := 203 / 50) (q := 1136970 / 1000000) (r := 1176987 / 1000000) (by norm_num) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) (by norm_num)
    · simpa [r20Num] using theta3_le_rat_small (c := 20) (yLo := 137 / 25) (q := 1321701 / 1000000) (r := 1332898 / 1000000) (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num)
    · simpa [r20Num] using theta3_le_rat_small (c := 20) (yLo := 741 / 100) (q := 1536446 / 1000000) (r := 1538398 / 1000000) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
    · simpa [r20Num] using theta3_le_rat_small (c := 20) (yLo := 501 / 50) (q := 1786082 / 1000000) (r := 1786272 / 1000000) (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
    · simpa [r20Num] using theta3_le_rat_small (c := 20) (yLo := 677 / 50) (q := 2076279 / 1000000) (r := 2076289 / 1000000) (by norm_num) (by norm_num) (by norm_num) 11 (by norm_num) (by norm_num) (by norm_num)
    · simpa [r20Num] using theta3_le_rat_small (c := 20) (yLo := 183 / 10) (q := 2413625 / 1000000) (r := 2413626 / 1000000) (by norm_num) (by norm_num) (by norm_num) 12 (by norm_num) (by norm_num) (by norm_num)
  · have hchk := List.all_eq_true.mp r20TailCheck_all u (List.mem_range.mpr (by omega))
    unfold r20TailCheck at hchk; simp only [h13, ↓reduceIte] at hchk
    obtain ⟨hsqN, hyN, hrN⟩ := of_decide_eq_true hchk
    have hsqQ : (3141593 / 1000000 : Rat) * (50 : Rat) ^ u ≤
        ((q20Num u : Rat) / 1000000) ^ 2 * 20 * (37 : Rat) ^ u := by
      have h' : ((3141593 * 1000000 * 1000000 * 50 ^ u : Nat) : Rat) ≤
          ((1000000 * 20 * (q20Num u) ^ 2 * 37 ^ u : Nat) : Rat) := by exact_mod_cast hsqN
      push_cast at h'
      have hdiv := div_le_div_of_nonneg_right h' (by norm_num : (0 : Rat) ≤ 1000000 * 1000000 * 1000000)
      have hl : (3141593 * 1000000 * 1000000 * (50 : Rat) ^ u) / (1000000 * 1000000 * 1000000) =
          (3141593 / 1000000 : Rat) * (50 : Rat) ^ u := by ring
      have hr : (1000000 * 20 * (q20Num u : Rat) ^ 2 * (37 : Rat) ^ u) / (1000000 * 1000000 * 1000000) =
          ((q20Num u : Rat) / 1000000) ^ 2 * 20 * (37 : Rat) ^ u := by ring
      linarith
    have hyQ : (20 : Rat) * 20 * (37 : Rat) ^ u ≤ (98696 / 10000 : Rat) * (50 : Rat) ^ u := by
      have h' : ((20 * 10000 * 20 * 37 ^ u : Nat) : Rat) ≤ ((98696 * 50 ^ u : Nat) : Rat) := by
        exact_mod_cast hyN
      push_cast at h'; linarith
    have hdualQ : ((q20Num u : Rat) / 1000000) *
        (1 + 2 / ((1 + ((20 : Rat) / 4) + ((20 : Rat) / 4) ^ 2 / 2 + ((20 : Rat) / 4) ^ 3 / 6 +
          ((20 : Rat) / 4) ^ 4 / 24 + ((20 : Rat) / 4) ^ 5 / 120) ^ 4 - 1)) ≤
        (r20Num u : Rat) / 1000000 := by
      have ht := taylor5_20_bound
      have hqnn : (0 : Rat) ≤ (q20Num u : Rat) / 1000000 := by positivity
      have h1 := mul_le_mul_of_nonneg_left (show (1 : Rat) + 2 / ((1 + ((20 : Rat) / 4) +
        ((20 : Rat) / 4) ^ 2 / 2 + ((20 : Rat) / 4) ^ 3 / 6 + ((20 : Rat) / 4) ^ 4 / 24 +
        ((20 : Rat) / 4) ^ 5 / 120) ^ 4 - 1) ≤ 1 + 1 / 34000000 by linarith) hqnn
      have h2 : ((q20Num u : Rat) / 1000000) * (1 + 1 / 34000000) ≤ (r20Num u : Rat) / 1000000 := by
        have h' : ((q20Num u * 34000001 : Nat) : Rat) ≤ ((r20Num u * 34000000 : Nat) : Rat) := by
          exact_mod_cast hrN
        push_cast at h'; linarith
      exact h1.trans h2
    have hres := theta3_le_rat_small (c := 20) (yLo := 20) (q := (q20Num u : Rat) / 1000000)
      (r := (r20Num u : Rat) / 1000000) (by norm_num) (by norm_num) (by positivity) u hsqQ hyQ hdualQ
    simpa only [Rat.cast_ofNat] using hres

def rTauNum : Nat → Nat
  | 0 => 1165567 | 1 => 1315951 | 2 => 1517224 | 3 => 1761234 | 4 => 2047125
  | 5 => 2379720 | 6 => 2766369 | 7 => 3215838 | 8 => 3738335 | 9 => 4345726
  | 10 => 5051804 | 11 => 5872603 | 12 => 6826762 | 13 => 7935949 | 14 => 9225353
  | 15 => 10724255 | 16 => 12466693 | 17 => 14492236 | 18 => 16846881 | 19 => 19584102
  | 20 => 22766055 | 21 => 26465002 | 22 => 30764939 | 23 => 35763516 | 24 => 41574243
  | 25 => 48329075 | 26 => 56181408 | 27 => 65309560 | 28 => 75920822 | 29 => 88256162
  | 30 => 102595705 | 31 => 119265083 | 32 => 138642844 | 33 => 161169031 | 34 => 187355193
  | 35 => 217795988 | 36 => 253182693 | 37 => 294318902 | 38 => 342138775 | 39 => 397728246
  | 40 => 462349694 | 41 => 537470602 | 42 => 624796884 | 43 => 726311625 | 44 => 844320113
  | 45 => 981502195 | 46 => 1140973126 | 47 => 1326354318 | 48 => 1541855575 | 49 => 1792370699
  | 50 => 2083588615 | 51 => 2422122566 | 52 => 2815660289 | 53 => 3273138602 | 54 => 3804946337
  | 55 => 4423160273 | 56 => 5141819374 | 57 => 5977243611 | 58 => 6948404560 | 59 => 8077356230
  | 60 => 9389735891 | 61 => 10915346258 | 62 => 12688832285 | 63 => 14750467914 | 64 => 17147070654
  | 65 => 19933064749 | 66 => 23171717100 | 67 => 26936573985 | 68 => 31313131215 | 69 => 36400775655
  | 70 => 42315042183 | 71 => 49190237371 | 72 => 57182489436
  | _ => 0

private def qTauNum : Nat → Nat
  | 6 => 2766368 | 7 => 3215837 | 8 => 3738334 | 9 => 4345725 | 10 => 5051803
  | 11 => 5872602 | 12 => 6826761 | 13 => 7935948 | 14 => 9225352 | 15 => 10724254
  | 16 => 12466692 | 17 => 14492235 | 18 => 16846880 | 19 => 19584101 | 20 => 22766054
  | 21 => 26465001 | 22 => 30764938 | 23 => 35763514 | 24 => 41574241 | 25 => 48329073
  | 26 => 56181406 | 27 => 65309558 | 28 => 75920819 | 29 => 88256159 | 30 => 102595701
  | 31 => 119265079 | 32 => 138642839 | 33 => 161169026 | 34 => 187355187 | 35 => 217795981
  | 36 => 253182685 | 37 => 294318893 | 38 => 342138764 | 39 => 397728234 | 40 => 462349680
  | 41 => 537470586 | 42 => 624796865 | 43 => 726311603 | 44 => 844320088 | 45 => 981502166
  | 46 => 1140973092 | 47 => 1326354278 | 48 => 1541855529 | 49 => 1792370646 | 50 => 2083588553
  | 51 => 2422122494 | 52 => 2815660206 | 53 => 3273138505 | 54 => 3804946225 | 55 => 4423160142
  | 56 => 5141819222 | 57 => 5977243435 | 58 => 6948404355 | 59 => 8077355992 | 60 => 9389735614
  | 61 => 10915345936 | 62 => 12688831911 | 63 => 14750467480 | 64 => 17147070149 | 65 => 19933064162
  | 66 => 23171716418 | 67 => 26936573192 | 68 => 31313130294 | 69 => 36400774584 | 70 => 42315040938
  | 71 => 49190235924 | 72 => 57182487754
  | _ => 0

private def rTauTailCheck (u : Nat) : Bool :=
  if u < 6 then true
  else
    let q := qTauNum u
    let r := rTauNum u
    decide (3141593 * 1000000 * 1000000 * 2 * 50 ^ u ≤ 1000000 * 5 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 5 * 37 ^ u ≤ 98696 * 2 * 50 ^ u ∧
      q * 34000001 ≤ r * 34000000)

private theorem rTauTailCheck_all : (List.range 73).all rTauTailCheck = true := by decide

theorem theta3_tau_le {u : Nat} (hu : u ≤ 72) :
    theta3 (((5 : ℝ) / 2) * (((37 : ℝ) / 50) ^ u)) ≤ (((rTauNum u : Rat) / 1000000 : Rat) : ℝ) := by
  have h52 : ((5 : ℝ) / 2) = (((5 / 2 : Rat) : ℝ)) := by norm_num
  rw [h52]
  by_cases h6 : u < 6
  · interval_cases u
    · simpa [rTauNum] using theta3_le_rat_small (c := 5 / 2) (yLo := 197 / 50) (q := 1120999 / 1000000) (r := 1165567 / 1000000) (by norm_num) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
    · simpa [rTauNum] using theta3_le_rat_small (c := 5 / 2) (yLo := 533 / 100) (q := 1303135 / 1000000) (r := 1315951 / 1000000) (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num)
    · simpa [rTauNum] using theta3_le_rat_small (c := 5 / 2) (yLo := 36 / 5) (q := 1514863 / 1000000) (r := 1517224 / 1000000) (by norm_num) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num) (by norm_num)
    · simpa [rTauNum] using theta3_le_rat_small (c := 5 / 2) (yLo := 487 / 50) (q := 1760992 / 1000000) (r := 1761234 / 1000000) (by norm_num) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num) (by norm_num)
    · simpa [rTauNum] using theta3_le_rat_small (c := 5 / 2) (yLo := 329 / 25) (q := 2047112 / 1000000) (r := 2047125 / 1000000) (by norm_num) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num) (by norm_num)
    · simpa [rTauNum] using theta3_le_rat_small (c := 5 / 2) (yLo := 1779 / 100) (q := 2379719 / 1000000) (r := 2379720 / 1000000) (by norm_num) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num) (by norm_num)
  · have hchk := List.all_eq_true.mp rTauTailCheck_all u (List.mem_range.mpr (by omega))
    unfold rTauTailCheck at hchk; simp only [h6, ↓reduceIte] at hchk
    obtain ⟨hsqN, hyN, hrN⟩ := of_decide_eq_true hchk
    have hsqQ : (3141593 / 1000000 : Rat) * (50 : Rat) ^ u ≤
        ((qTauNum u : Rat) / 1000000) ^ 2 * (5 / 2) * (37 : Rat) ^ u := by
      have h' : ((3141593 * 1000000 * 1000000 * 2 * 50 ^ u : Nat) : Rat) ≤
          ((1000000 * 5 * (qTauNum u) ^ 2 * 37 ^ u : Nat) : Rat) := by exact_mod_cast hsqN
      push_cast at h'
      have hdiv := div_le_div_of_nonneg_right h' (by norm_num : (0 : Rat) ≤ 2 * 1000000 * 1000000 * 1000000)
      have hl : (3141593 * 1000000 * 1000000 * 2 * (50 : Rat) ^ u) / (2 * 1000000 * 1000000 * 1000000) =
          (3141593 / 1000000 : Rat) * (50 : Rat) ^ u := by ring
      have hr : (1000000 * 5 * (qTauNum u : Rat) ^ 2 * (37 : Rat) ^ u) / (2 * 1000000 * 1000000 * 1000000) =
          ((qTauNum u : Rat) / 1000000) ^ 2 * (5 / 2) * (37 : Rat) ^ u := by ring
      linarith
    have hyQ : (20 : Rat) * (5 / 2) * (37 : Rat) ^ u ≤ (98696 / 10000 : Rat) * (50 : Rat) ^ u := by
      have h' : ((20 * 10000 * 5 * 37 ^ u : Nat) : Rat) ≤ ((98696 * 2 * 50 ^ u : Nat) : Rat) := by
        exact_mod_cast hyN
      push_cast at h'; linarith
    have hdualQ : ((qTauNum u : Rat) / 1000000) *
        (1 + 2 / ((1 + ((20 : Rat) / 4) + ((20 : Rat) / 4) ^ 2 / 2 + ((20 : Rat) / 4) ^ 3 / 6 +
          ((20 : Rat) / 4) ^ 4 / 24 + ((20 : Rat) / 4) ^ 5 / 120) ^ 4 - 1)) ≤
        (rTauNum u : Rat) / 1000000 := by
      have ht := taylor5_20_bound
      have hqnn : (0 : Rat) ≤ (qTauNum u : Rat) / 1000000 := by positivity
      have h1 := mul_le_mul_of_nonneg_left (show (1 : Rat) + 2 / ((1 + ((20 : Rat) / 4) +
        ((20 : Rat) / 4) ^ 2 / 2 + ((20 : Rat) / 4) ^ 3 / 6 + ((20 : Rat) / 4) ^ 4 / 24 +
        ((20 : Rat) / 4) ^ 5 / 120) ^ 4 - 1) ≤ 1 + 1 / 34000000 by linarith) hqnn
      have h2 : ((qTauNum u : Rat) / 1000000) * (1 + 1 / 34000000) ≤ (rTauNum u : Rat) / 1000000 := by
        have h' : ((qTauNum u * 34000001 : Nat) : Rat) ≤ ((rTauNum u * 34000000 : Nat) : Rat) := by
          exact_mod_cast hrN
        push_cast at h'; linarith
      exact h1.trans h2
    exact theta3_le_rat_small (c := 5 / 2) (yLo := 20) (q := (qTauNum u : Rat) / 1000000)
      (r := (rTauNum u : Rat) / 1000000) (by norm_num) (by norm_num) (by positivity) u hsqQ hyQ hdualQ

private theorem theta3_dual_tau_le :
    theta3 (Real.pi ^ 2 / ((5 : ℝ) / 2)) ≤ ((1039475 / 1000000 : Rat) : ℝ) := by
  have hpi : (3.1415926 : ℝ) < Real.pi := by have := Real.pi_gt_d20; linarith
  have hlo : (((3947 / 1000 : Rat) : ℝ)) ≤ Real.pi ^ 2 / ((5 : ℝ) / 2) := by
    push_cast; nlinarith
  have h1 : theta3 (Real.pi ^ 2 / ((5 : ℝ) / 2)) ≤ theta3 (((3947 / 1000 : Rat) : ℝ)) :=
    theta3_antitone (by norm_num) hlo
  have h2 := theta3_le_rat_large (c := 3947 / 1000) (aLo := 3947 / 1000) (r := 1039475 / 1000000)
    (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
  simpa using h1.trans (by simpa using h2)

private theorem exp_nat_le_3set (k : Nat) (B : Nat)
    (hB : ((27182818286 / 10000000000 : Rat) ^ k) ≤ (B : Rat)) :
    Real.exp (k : ℝ) ≤ (B : ℝ) := by
  have he : Real.exp 1 ≤ ((27182818286 / 10000000000 : Rat) : ℝ) := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
  rw [hk]
  have hpow := pow_le_pow_left₀ (Real.exp_pos 1).le he k
  have hBR : (((27182818286 / 10000000000 : Rat) : ℝ)) ^ k ≤ (B : ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hB; simpa only [Rat.cast_pow, Rat.cast_natCast] using h'
  exact hpow.trans hBR

private theorem dual_fac_le_3set (c2 dualNum : Nat) (hc2 : 0 < c2)
    (hsq : 3141593 * 1039475 ^ 2 ≤ 1000000 * c2 * dualNum ^ 2) :
    Real.sqrt (Real.pi / (c2 : ℝ)) * theta3 (Real.pi ^ 2 / ((5 : ℝ) / 2)) ≤
      (((dualNum : Rat) / 1000000 : Rat) : ℝ) := by
  have hc2R : (0 : ℝ) < (c2 : ℝ) := by exact_mod_cast hc2
  have hpi : Real.pi ≤ (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; linarith
  have hth := theta3_dual_tau_le
  have hth_nn : 0 ≤ theta3 (Real.pi ^ 2 / ((5 : ℝ) / 2)) :=
    (theta3_pos (div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num))).le
  have hprod : Real.sqrt (Real.pi / (c2 : ℝ)) * theta3 (Real.pi ^ 2 / ((5 : ℝ) / 2)) ≤
      Real.sqrt ((3141593 / 1000000 : ℝ) / (c2 : ℝ)) * ((1039475 / 1000000 : Rat) : ℝ) :=
    mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hpi hc2R.le)) hth hth_nn (Real.sqrt_nonneg _)
  have hsqR : (Real.sqrt ((3141593 / 1000000 : ℝ) / (c2 : ℝ)) * ((1039475 / 1000000 : Rat) : ℝ)) ^ 2 ≤
      (((dualNum : Rat) / 1000000 : Rat) : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hN : ((3141593 * 1039475 ^ 2 : Nat) : ℝ) ≤ ((1000000 * c2 * dualNum ^ 2 : Nat) : ℝ) := by
      exact_mod_cast hsq
    push_cast at hN ⊢
    rw [div_mul_eq_mul_div, div_le_iff₀ hc2R]
    have hdiv := div_le_div_of_nonneg_right hN (by positivity : (0 : ℝ) ≤ 1000000 * 1000000 * 1000000)
    have h1 : (3141593 : ℝ) / 1000000 * ((1039475 : ℝ) / 1000000) ^ 2 =
        (3141593 * 1039475 ^ 2 : ℝ) / (1000000 * 1000000 * 1000000) := by ring
    have h2 : ((dualNum : ℝ) / 1000000) ^ 2 * (c2 : ℝ) =
        (1000000 * (c2 : ℝ) * (dualNum : ℝ) ^ 2) / (1000000 * 1000000 * 1000000) := by ring
    linarith
  have hrhs_nn : (0 : ℝ) ≤ (((dualNum : Rat) / 1000000 : Rat) : ℝ) := by positivity
  have hlhs_nn : (0 : ℝ) ≤ Real.sqrt ((3141593 / 1000000 : ℝ) / (c2 : ℝ)) * ((1039475 / 1000000 : Rat) : ℝ) := by
    positivity
  have h2 : Real.sqrt ((3141593 / 1000000 : ℝ) / (c2 : ℝ)) * ((1039475 / 1000000 : Rat) : ℝ) ≤
      (((dualNum : Rat) / 1000000 : Rat) : ℝ) := by
    nlinarith [sq_nonneg ((((dualNum : Rat) / 1000000 : Rat) : ℝ) -
      Real.sqrt ((3141593 / 1000000 : ℝ) / (c2 : ℝ)) * ((1039475 / 1000000 : Rat) : ℝ))]
  exact hprod.trans h2

/-- Certified `c2` candidate list `(c2, expHi, tcNum, dualNum)` ordered for instant `decide` short-circuiting. -/
def c2Specs3Set : List (Nat × Nat × Nat × Nat) :=
  [(16, 8886111, 1000001, 460606),
   (18, 65659970, 1000001, 434263),
   (14, 1202605, 1000004, 492408),
   (20, 485165196, 1000001, 411978),
   (12, 162755, 1000018, 531862),
   (24, 26489122163, 1000001, 376083),
   (8, 2981, 1000718, 651395)]

private theorem c2Specs3Set_valid :
    ∀ p ∈ c2Specs3Set,
      0 < p.1 ∧ ((5 : ℝ) / 2) < (p.1 : ℝ) ∧
      Real.exp (p.1 : ℝ) ≤ (p.2.1 : ℝ) ∧
      theta3 (p.1 : ℝ) ≤ (((p.2.2.1 : Rat) / 1000000 : Rat) : ℝ) ∧
      Real.sqrt (Real.pi / (p.1 : ℝ)) * theta3 (Real.pi ^ 2 / ((5 : ℝ) / 2)) ≤
        (((p.2.2.2 : Rat) / 1000000 : Rat) : ℝ) := by
  intro p hp
  simp only [c2Specs3Set, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by norm_num, exp_nat_le_3set 16 8886111 (by norm_num),
      by simpa using theta3_le_rat_large (c := 16) (aLo := 16) (r := 1000001 / 1000000) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num),
      dual_fac_le_3set 16 460606 (by decide) (by decide)⟩
  · exact ⟨by decide, by norm_num, exp_nat_le_3set 18 65659970 (by norm_num),
      by simpa using theta3_le_rat_large (c := 18) (aLo := 18) (r := 1000001 / 1000000) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num),
      dual_fac_le_3set 18 434263 (by decide) (by decide)⟩
  · exact ⟨by decide, by norm_num, exp_nat_le_3set 14 1202605 (by norm_num),
      by simpa using theta3_le_rat_large (c := 14) (aLo := 14) (r := 1000004 / 1000000) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num),
      dual_fac_le_3set 14 492408 (by decide) (by decide)⟩
  · exact ⟨by decide, by norm_num, exp_nat_le_3set 20 485165196 (by norm_num),
      by simpa using theta3_le_rat_large (c := 20) (aLo := 20) (r := 1000001 / 1000000) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num),
      dual_fac_le_3set 20 411978 (by decide) (by decide)⟩
  · exact ⟨by decide, by norm_num, exp_nat_le_3set 12 162755 (by norm_num),
      by simpa using theta3_le_rat_large (c := 12) (aLo := 12) (r := 1000018 / 1000000) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num),
      dual_fac_le_3set 12 531862 (by decide) (by decide)⟩
  · exact ⟨by decide, by norm_num, exp_nat_le_3set 24 26489122163 (by norm_num),
      by simpa using theta3_le_rat_large (c := 24) (aLo := 24) (r := 1000001 / 1000000) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num),
      dual_fac_le_3set 24 376083 (by decide) (by decide)⟩
  · exact ⟨by decide, by norm_num, by simpa using exp8_le,
      by simpa [r8Rat, r8Num] using theta3_8_le,
      dual_fac_le_3set 8 651395 (by decide) (by decide)⟩

private def prodIccListAux (f : Nat → Nat) (acc idx : Nat) : Nat → List Nat
  | 0 => [acc]
  | n + 1 => acc :: prodIccListAux f (acc * f idx) (idx + 1) n

private theorem prodIccListAux_getD (f : Nat → Nat) :
    ∀ n acc idx m, m ≤ n →
      (prodIccListAux f acc idx n).getD m 0 = acc * ∏ k ∈ Finset.Ico idx (idx + m), f k
  | 0, acc, idx, m, hm => by
      have hm0 : m = 0 := by omega
      subst hm0; simp [prodIccListAux]
  | n + 1, acc, idx, 0, _ => by simp [prodIccListAux]
  | n + 1, acc, idx, m + 1, hm => by
      simp only [prodIccListAux, List.getD_cons_succ]
      rw [prodIccListAux_getD f n (acc * f idx) (idx + 1) m (by omega)]
      have h1 : idx + 1 + m = idx + (m + 1) := by omega
      have hIco : Finset.Ico idx (idx + (m + 1)) = insert idx (Finset.Ico (idx + 1) (idx + (m + 1))) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h1, mul_assoc, hIco, Finset.prod_insert (by simp)]

private theorem prodIccList_getD (f : Nat → Nat) {n m : Nat} (hm : m ≤ n) :
    (prodIccListAux f 1 1 n).getD m 0 = ∏ k ∈ Finset.Icc 1 m, f k := by
  rw [prodIccListAux_getD f n 1 1 m hm, one_mul]
  have hset : Finset.Ico 1 (1 + m) = Finset.Icc 1 m := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hset]

/-- Pure-`Nat` fast 3-Set Poisson-Ball + Telescoping `chernoffSR` checker for `(s, gNum / gDen, nodeUB)`. -/
def precondCheck3SetNat (s gNum gDen nodeUB : Nat) : Bool :=
  let scale : Nat := 1000000 ^ (s - 1)
  let scale2 : Nat := scale * scale
  let gNumS : Nat := gNum ^ s
  let gDen2S : Nat := gDen ^ (2 * s)
  let prods8 := prodIccListAux r8Num 1 1 s
  let prods20 := prodIccListAux r20Num 1 1 s
  let prodsTau := prodIccListAux rTauNum 1 1 s
  let rT0 : Nat := rTauNum 0
  (List.range s).all fun mC =>
    let m : Nat := s - 1 - mC
    let b1_8 : Bool :=
      decide (2981 * s < nodeUB) &&
      decide (2981 * (s - 1) * (r8Num 0) ^ mC * prods8.getD m 0 ≤ 2 * (nodeUB - 2981 * s) * scale)
    let b1_20 : Bool :=
      decide (485165196 * s < nodeUB) &&
      decide (485165196 * (s - 1) * (r20Num 0) ^ mC * prods20.getD m 0 ≤ 2 * (nodeUB - 485165196 * s) * scale)
    b1_8 || b1_20 ||
    c2Specs3Set.any fun spec =>
      let expHi := spec.2.1
      let tcNum := spec.2.2.1
      let dualNum := spec.2.2.2
      decide (expHi * s < nodeUB) &&
      let rem := 2 * (nodeUB - expHi * s)
      let remSq := rem * rem * scale2 * gDen2S
      let pref := expHi * (s - 1) * tcNum ^ mC
      let q : Nat := (mC * (mC + 1)) / 2
      let p50 := 50 ^ q
      let p37 := 37 ^ q
      (List.range (m + 1)).all fun mB =>
        let mA : Nat := m - mB
        let rT0B := rT0 ^ mB
        let b2A : Bool := decide (pref * rT0B * prodsTau.getD mA 0 ≤ rem * scale)
        let b2B : Bool := decide ((pref * rT0B * dualNum ^ mA * gNumS) ^ 2 * p50 ≤ remSq * p37)
        b2A || b2B

private theorem telescoping_profile_bound {s : Nat} (hs : 2 ≤ s)
    {gsRatio : Nat → ℝ} (hpos : ∀ u < s, 0 < gsRatio u)
    {c : ℝ} (hc : 0 < c) {expHi nodeUB : Nat}
    (hexp : Real.exp c ≤ (expHi : ℝ)) (hsub : expHi * s < nodeUB)
    (hprod : ((expHi : ℝ) * ((s - 1 : Nat) : ℝ)) *
      ∏ j ∈ Finset.Ico 1 s, theta3 (c * gsRatio j) ≤ (2 * (nodeUB - expHi * s) : Nat)) :
    Real.exp c *
      chernoffSR (fun u => if u < s then theta3 (c * gsRatio u) else 1)
        (fun u => if u < s then (theta3 (c * gsRatio u) - 1) / 2 else 0) (s - 1) ≤
      (nodeUB : ℝ) := by
  let fZ : Nat → ℝ := fun u => if u < s then theta3 (c * gsRatio u) else 1
  let fP : Nat → ℝ := fun u => if u < s then (theta3 (c * gsRatio u) - 1) / 2 else 0
  have hfZ_ge1 : ∀ j, 1 ≤ fZ j := fun j => by
    dsimp [fZ]; split_ifs with hj
    · exact theta3_ge_one (mul_pos hc (hpos j hj))
    · exact le_rfl
  have hfP_le : ∀ j, fP j ≤ (fZ j - 1) / 2 := fun j => by
    dsimp [fP, fZ]; split_ifs with hj <;> linarith
  have hSR := chernoffSR_le_telescoping fZ fP hfZ_ge1 hfP_le (s - 1)
  have hsub1 : (s - 1) + 1 = s := by omega
  rw [hsub1] at hSR
  have hprod_eq : ∏ j ∈ Finset.Ico 1 s, fZ j =
      ∏ j ∈ Finset.Ico 1 s, theta3 (c * gsRatio j) := by
    refine Finset.prod_congr rfl fun j hj => by simp [fZ, (Finset.mem_Ico.mp hj).2]
  rw [hprod_eq] at hSR
  have hSR_nn : 0 ≤ chernoffSR fZ fP (s - 1) := by
    have hfP_nn : ∀ j, 0 ≤ fP j := fun j => by
      dsimp [fP]; split_ifs with hj
      · linarith [theta3_ge_one (mul_pos hc (hpos j hj))]
      · exact le_rfl
    linarith [chernoffSR_ge_one fZ fP (fun j => by linarith [hfZ_ge1 j]) hfP_nn (s - 1)]
  have hP_ge1 : (1 : ℝ) ≤ ∏ j ∈ Finset.Ico 1 s, theta3 (c * gsRatio j) := by
    rw [← hprod_eq]; exact prod_Ico_ge_one fZ hfZ_ge1 1 s
  have hSR_le2 : chernoffSR fZ fP (s - 1) ≤
      (s : ℝ) + ((s - 1 : Nat) : ℝ) / 2 * ∏ j ∈ Finset.Ico 1 s, theta3 (c * gsRatio j) := by
    have hnn : (0 : ℝ) ≤ ((s - 1 : Nat) : ℝ) / 2 := by positivity
    nlinarith
  have hcast_sub : ((2 * (nodeUB - expHi * s) : Nat) : ℝ) = 2 * ((nodeUB : ℝ) - (expHi : ℝ) * (s : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hsub), Nat.cast_mul]; push_cast; ring
  rw [hcast_sub] at hprod
  have hexp_nn : (0 : ℝ) ≤ (expHi : ℝ) := Nat.cast_nonneg _
  calc Real.exp c * chernoffSR fZ fP (s - 1)
      ≤ (expHi : ℝ) * chernoffSR fZ fP (s - 1) := mul_le_mul_of_nonneg_right hexp hSR_nn
    _ ≤ (expHi : ℝ) * ((s : ℝ) + ((s - 1 : Nat) : ℝ) / 2 * ∏ j ∈ Finset.Ico 1 s, theta3 (c * gsRatio j)) :=
        mul_le_mul_of_nonneg_left hSR_le2 hexp_nn
    _ = (expHi : ℝ) * (s : ℝ) + ((expHi : ℝ) * ((s - 1 : Nat) : ℝ) *
          ∏ j ∈ Finset.Ico 1 s, theta3 (c * gsRatio j)) / 2 := by ring
    _ ≤ (nodeUB : ℝ) := by linarith

private noncomputable def mkProfileAtC {s : Nat} (hs : 2 ≤ s)
    {gsRatio : Nat → ℝ} (hpos : ∀ u < s, 0 < gsRatio u)
    (c : ℝ) (hc : 0 < c) {expHi nodeUB : Nat}
    (hexp : Real.exp c ≤ (expHi : ℝ)) (hsub : expHi * s < nodeUB)
    (hprod : ((expHi : ℝ) * ((s - 1 : Nat) : ℝ)) *
      ∏ j ∈ Finset.Ico 1 s, theta3 (c * gsRatio j) ≤ (2 * (nodeUB - expHi * s) : Nat)) :
    ChernoffProfile s gsRatio where
  c := c
  hc_pos := hc
  fZ := fun u => if u < s then theta3 (c * gsRatio u) else 1
  fP := fun u => if u < s then (theta3 (c * gsRatio u) - 1) / 2 else 0
  hfZ_nn := fun u => by
    split_ifs with hu
    · exact (theta3_pos (mul_pos hc (hpos u hu))).le
    · norm_num
  hfP_nn := fun u => by
    split_ifs with hu
    · linarith [theta3_ge_one (mul_pos hc (hpos u hu))]
    · norm_num
  hfZ := fun u hu => by simp [hu]
  hfP := fun u hu => by simp [hu]
  nodeUB := nodeUB
  hnodeUB := telescoping_profile_bound hs hpos hc hexp hsub hprod

/-- **One-line 3-Set Poisson-Ball + Telescoping `ChernoffProfile` existence theorem** (`2 ≤ s ≤ 72`),
verified purely by fast integer `decide` (`precondCheck3SetNat`)! -/
theorem exists_precondProfile3Set {s : Nat} (hs : 2 ≤ s) (hs72 : s ≤ 72)
    {gsRatio : Nat → ℝ}
    (hpos : ∀ u < s, 0 < gsRatio u)
    (hr0 : gsRatio 0 = 1)
    (hlll : ∀ u < s - 1, ((37 : ℝ) / 50) * gsRatio u ≤ gsRatio (u + 1))
    (htrim : gsRatio (s - 1) ≤ 1)
    {gNum gDen : Nat} (hgNum : 0 < gNum) (hgDen : 0 < gDen)
    (hherm : (1 : ℝ) ≤ (((gNum : Rat) / (gDen : Rat) : Rat) : ℝ) ^ (2 * s) * ∏ u ∈ Finset.range s, gsRatio u)
    (nodeUB : Nat)
    (hchk : precondCheck3SetNat s gNum gDen nodeUB = true) :
    ∃ ch : ChernoffProfile s gsRatio, ch.nodeUB = nodeUB := by
  classical
  let y : Nat → ℝ := fun u => if hu : u < s then -Real.log (gsRatio u) else 0
  let α : ℝ := Real.log ((50 : ℝ) / 37)
  have hα : 0 < α := Real.log_pos (by norm_num)
  have hy0 : y 0 = 0 := by simp [y, show 0 < s by omega, hr0]
  have hstep : ∀ i < s - 1, y (i + 1) ≤ y i + α := by
    intro i hi
    simp only [y, show i + 1 < s by omega, show i < s by omega, ↓reduceDIte]
    have h1 := hlll i hi
    have hgi := hpos i (by omega)
    have hlog := Real.log_le_log (mul_pos (by norm_num) hgi) h1
    rw [Real.log_mul (by norm_num) hgi.ne'] at hlog
    have hinv : Real.log ((37 : ℝ) / 50) = -α := by
      dsimp [α]; rw [← Real.log_inv]; norm_num
    linarith
  have htrim_y : 0 ≤ y (s - 1) := by
    simp only [y, show s - 1 < s by omega, ↓reduceDIte]
    have hlog := Real.log_nonpos (hpos (s - 1) (by omega)).le htrim
    linarith
  have hGammaR : (0 : ℝ) < (((gNum : Rat) / (gDen : Rat) : Rat) : ℝ) := by
    push_cast; exact div_pos (by exact_mod_cast hgNum) (by exact_mod_cast hgDen)
  have hherm_y : ∑ i ∈ Finset.range s, y i ≤ 2 * (s : ℝ) * Real.log (((gNum : Rat) / (gDen : Rat) : Rat) : ℝ) := by
    have hprod_pos : 0 < ∏ u ∈ Finset.range s, gsRatio u :=
      Finset.prod_pos fun u hu => hpos u (Finset.mem_range.mp hu)
    have hlog := Real.log_le_log zero_lt_one hherm
    rw [Real.log_one, Real.log_mul (pow_pos hGammaR _).ne' hprod_pos.ne',
      Real.log_pow, Real.log_prod (fun u hu => (hpos u (Finset.mem_range.mp hu)).ne')] at hlog
    have hsum_eq : ∑ i ∈ Finset.range s, y i = -∑ i ∈ Finset.range s, Real.log (gsRatio i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => by simp [y, Finset.mem_range.mp hi]
    rw [hsum_eq]; push_cast at hlog ⊢; linarith
  have hexp_pow : ∀ k : Nat, Real.exp (-(k : ℝ) * α) = ((37 : ℝ) / 50) ^ k := fun k => by
    dsimp [α]
    rw [show -(k : ℝ) * Real.log ((50 : ℝ) / 37) = (k : ℝ) * Real.log ((37 : ℝ) / 50) by
      rw [show ((37 : ℝ) / 50) = ((50 : ℝ) / 37)⁻¹ by norm_num, Real.log_inv]; ring]
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hprod_y : ∀ c : ℝ, ∏ j ∈ Finset.Ico 1 s, theta3 (c * gsRatio j) =
      ∏ j ∈ Finset.Ico 1 s, theta3 (c * Real.exp (-y j)) := fun c =>
    Finset.prod_congr rfl fun j hj => by
      have hjs : j < s := (Finset.mem_Ico.mp hj).2
      simp only [y, hjs, ↓reduceDIte, neg_neg, Real.exp_log (hpos j hjs)]
  let mC := nonposCard y s
  have hmC_lt : mC < s := nonposCard_lt (by omega)
  let m := s - 1 - mC
  -- Extract the verified branch for `mC` from `precondCheck3SetNat`
  have hchk_mC := List.all_eq_true.mp hchk mC (List.mem_range.mpr hmC_lt)
  dsimp only [precondCheck3SetNat] at hchk_mC
  -- Check `b1_8` first, then `b1_20`, then `c2Specs3Set.any`!
  by_cases hb1_8 :
      (decide (2981 * s < nodeUB) &&
        decide (2981 * (s - 1) * (r8Num 0) ^ mC * (prodIccListAux r8Num 1 1 s).getD m 0 ≤
          2 * (nodeUB - 2981 * s) * 1000000 ^ (s - 1))) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1_8
    rcases hb1_8 with ⟨hsub, hnat⟩
    rw [prodIccList_getD r8Num (by omega)] at hnat
    refine ⟨mkProfileAtC hs hpos 8 (by norm_num) (by simpa using exp8_le) hsub ?_, rfl⟩
    rw [hprod_y 8]
    have hF := forward_run_prod_le_mC hs (by norm_num : (0 : ℝ) < 8) hα hy0 hstep
    have htc : theta3 (8 : ℝ) ≤ (r8Num 0 : ℝ) / 1000000 := by
      simpa [r8Rat] using theta3_8_le
    have hpk : ∏ k ∈ Finset.Icc 1 m, theta3 ((8 : ℝ) * Real.exp (-(k : ℝ) * α)) ≤
        ∏ k ∈ Finset.Icc 1 m, ((r8Num k : ℝ) / 1000000) := by
      refine finset_prod_le_prod _ (fun k _ => (theta3_pos (mul_pos (by norm_num) (Real.exp_pos _))).le) fun k hk => ?_
      rw [hexp_pow k]
      have hk' := Finset.mem_Icc.mp hk
      simpa [r8Rat] using theta3_c8_le (u := k) (by omega)
    have hprod_le : ∏ j ∈ Finset.Ico 1 s, theta3 ((8 : ℝ) * Real.exp (-y j)) ≤
        ((r8Num 0 : ℝ) ^ mC * ∏ k ∈ Finset.Icc 1 m, (r8Num k : ℝ)) / (1000000 : ℝ) ^ (s - 1) := by
      have h1 := hF.trans (mul_le_mul (pow_le_pow_left₀ (theta3_pos (by norm_num)).le htc _) hpk
        (Finset.prod_nonneg fun _ _ => (theta3_pos (mul_pos (by norm_num) (Real.exp_pos _))).le) (by positivity))
      rw [div_pow, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] at h1
      have hsc : (1000000 : ℝ) ^ mC * (1000000 : ℝ) ^ m = (1000000 : ℝ) ^ (s - 1) := by
        rw [← pow_add]; congr 1; dsimp [m]; omega
      calc ∏ j ∈ Finset.Ico 1 s, theta3 ((8 : ℝ) * Real.exp (-y j))
          ≤ (r8Num 0 : ℝ) ^ mC / (1000000 : ℝ) ^ mC *
              ((∏ k ∈ Finset.Icc 1 m, (r8Num k : ℝ)) / (1000000 : ℝ) ^ m) := h1
        _ = ((r8Num 0 : ℝ) ^ mC * ∏ k ∈ Finset.Icc 1 m, (r8Num k : ℝ)) /
              ((1000000 : ℝ) ^ mC * (1000000 : ℝ) ^ m) := by ring
        _ = ((r8Num 0 : ℝ) ^ mC * ∏ k ∈ Finset.Icc 1 m, (r8Num k : ℝ)) / (1000000 : ℝ) ^ (s - 1) := by rw [hsc]
    have hnatR : ((2981 * (s - 1) * (r8Num 0) ^ mC * ∏ k ∈ Finset.Icc 1 m, r8Num k : Nat) : ℝ) ≤
        ((2 * (nodeUB - 2981 * s) * 1000000 ^ (s - 1) : Nat) : ℝ) := by exact_mod_cast hnat
    have hsc_pos : (0 : ℝ) < (1000000 : ℝ) ^ (s - 1) := by positivity
    have hdiv := div_le_div_of_nonneg_right hnatR hsc_pos.le
    push_cast at hdiv
    have hcomb := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ (2981 : ℝ) * ((s - 1 : Nat) : ℝ))
    have hre : (2981 : ℝ) * ((s - 1 : Nat) : ℝ) *
        (((r8Num 0 : ℝ) ^ mC * ∏ k ∈ Finset.Icc 1 m, (r8Num k : ℝ)) / (1000000 : ℝ) ^ (s - 1)) =
        (2981 * ((s - 1 : Nat) : ℝ) * (r8Num 0 : ℝ) ^ mC * ∏ k ∈ Finset.Icc 1 m, (r8Num k : ℝ)) /
          (1000000 : ℝ) ^ (s - 1) := by ring
    have hrhs : ((2 * (nodeUB - 2981 * s) : Nat) : ℝ) * (1000000 : ℝ) ^ (s - 1) / (1000000 : ℝ) ^ (s - 1) =
        ((2 * (nodeUB - 2981 * s) : Nat) : ℝ) := mul_div_cancel_right₀ _ hsc_pos.ne'
    push_cast at hrhs ⊢
    linarith
  · by_cases hb1_20 :
        (decide (485165196 * s < nodeUB) &&
          decide (485165196 * (s - 1) * (r20Num 0) ^ mC * (prodIccListAux r20Num 1 1 s).getD m 0 ≤
            2 * (nodeUB - 485165196 * s) * 1000000 ^ (s - 1))) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1_20
      rcases hb1_20 with ⟨hsub, hnat⟩
      rw [prodIccList_getD r20Num (by omega)] at hnat
      refine ⟨mkProfileAtC hs hpos 20 (by norm_num) (exp_nat_le_3set 20 485165196 (by norm_num)) hsub ?_, rfl⟩
      rw [hprod_y 20]
      have hF := forward_run_prod_le_mC hs (by norm_num : (0 : ℝ) < 20) hα hy0 hstep
      have htc : theta3 (20 : ℝ) ≤ (r20Num 0 : ℝ) / 1000000 := by
        simpa using theta3_c20_le (u := 0) (by omega)
      have hpk : ∏ k ∈ Finset.Icc 1 m, theta3 ((20 : ℝ) * Real.exp (-(k : ℝ) * α)) ≤
          ∏ k ∈ Finset.Icc 1 m, ((r20Num k : ℝ) / 1000000) := by
        refine finset_prod_le_prod _ (fun k _ => (theta3_pos (mul_pos (by norm_num) (Real.exp_pos _))).le) fun k hk => ?_
        rw [hexp_pow k]
        have hk' := Finset.mem_Icc.mp hk
        simpa using theta3_c20_le (u := k) (by omega)
      have hprod_le : ∏ j ∈ Finset.Ico 1 s, theta3 ((20 : ℝ) * Real.exp (-y j)) ≤
          ((r20Num 0 : ℝ) ^ mC * ∏ k ∈ Finset.Icc 1 m, (r20Num k : ℝ)) / (1000000 : ℝ) ^ (s - 1) := by
        have h1 := hF.trans (mul_le_mul (pow_le_pow_left₀ (theta3_pos (by norm_num)).le htc _) hpk
          (Finset.prod_nonneg fun _ _ => (theta3_pos (mul_pos (by norm_num) (Real.exp_pos _))).le) (by positivity))
        rw [div_pow, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] at h1
        have hsc : (1000000 : ℝ) ^ mC * (1000000 : ℝ) ^ m = (1000000 : ℝ) ^ (s - 1) := by
          rw [← pow_add]; congr 1; dsimp [m]; omega
        calc ∏ j ∈ Finset.Ico 1 s, theta3 ((20 : ℝ) * Real.exp (-y j))
            ≤ (r20Num 0 : ℝ) ^ mC / (1000000 : ℝ) ^ mC *
                ((∏ k ∈ Finset.Icc 1 m, (r20Num k : ℝ)) / (1000000 : ℝ) ^ m) := h1
          _ = ((r20Num 0 : ℝ) ^ mC * ∏ k ∈ Finset.Icc 1 m, (r20Num k : ℝ)) /
                ((1000000 : ℝ) ^ mC * (1000000 : ℝ) ^ m) := by ring
          _ = ((r20Num 0 : ℝ) ^ mC * ∏ k ∈ Finset.Icc 1 m, (r20Num k : ℝ)) / (1000000 : ℝ) ^ (s - 1) := by rw [hsc]
      have hnatR : ((485165196 * (s - 1) * (r20Num 0) ^ mC * ∏ k ∈ Finset.Icc 1 m, r20Num k : Nat) : ℝ) ≤
          ((2 * (nodeUB - 485165196 * s) * 1000000 ^ (s - 1) : Nat) : ℝ) := by exact_mod_cast hnat
      have hsc_pos : (0 : ℝ) < (1000000 : ℝ) ^ (s - 1) := by positivity
      have hdiv := div_le_div_of_nonneg_right hnatR hsc_pos.le
      push_cast at hdiv
      have hcomb := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ (485165196 : ℝ) * ((s - 1 : Nat) : ℝ))
      have hre : (485165196 : ℝ) * ((s - 1 : Nat) : ℝ) *
          (((r20Num 0 : ℝ) ^ mC * ∏ k ∈ Finset.Icc 1 m, (r20Num k : ℝ)) / (1000000 : ℝ) ^ (s - 1)) =
          (485165196 * ((s - 1 : Nat) : ℝ) * (r20Num 0 : ℝ) ^ mC * ∏ k ∈ Finset.Icc 1 m, (r20Num k : ℝ)) /
            (1000000 : ℝ) ^ (s - 1) := by ring
      have hrhs : ((2 * (nodeUB - 485165196 * s) : Nat) : ℝ) * (1000000 : ℝ) ^ (s - 1) / (1000000 : ℝ) ^ (s - 1) =
          ((2 * (nodeUB - 485165196 * s) : Nat) : ℝ) := mul_div_cancel_right₀ _ hsc_pos.ne'
      push_cast at hrhs ⊢
      linarith
    · -- Branch 2: 3-Set Poisson-Ball at the winning `spec ∈ c2Specs3Set`!
      have hany : c2Specs3Set.any (fun spec =>
          decide (spec.2.1 * s < nodeUB) &&
          (List.range (m + 1)).all (fun mB =>
            decide (spec.2.1 * (s - 1) * spec.2.2.1 ^ mC * (rTauNum 0) ^ mB *
              (prodIccListAux rTauNum 1 1 s).getD (m - mB) 0 ≤
              2 * (nodeUB - spec.2.1 * s) * 1000000 ^ (s - 1)) ||
            decide ((spec.2.1 * (s - 1) * spec.2.2.1 ^ mC * (rTauNum 0) ^ mB *
              spec.2.2.2 ^ (m - mB) * gNum ^ s) ^ 2 * 50 ^ ((mC * (mC + 1)) / 2) ≤
              (2 * (nodeUB - spec.2.1 * s)) * (2 * (nodeUB - spec.2.1 * s)) *
                (1000000 ^ (s - 1) * 1000000 ^ (s - 1)) * gDen ^ (2 * s) * 37 ^ ((mC * (mC + 1)) / 2)))) = true := by
        have h1 : (decide (2981 * s < nodeUB) &&
            decide (2981 * (s - 1) * (r8Num 0) ^ mC * (prodIccListAux r8Num 1 1 s).getD m 0 ≤
              2 * (nodeUB - 2981 * s) * 1000000 ^ (s - 1))) = false := Bool.eq_false_iff.mpr hb1_8
        have h2 : (decide (485165196 * s < nodeUB) &&
            decide (485165196 * (s - 1) * (r20Num 0) ^ mC * (prodIccListAux r20Num 1 1 s).getD m 0 ≤
              2 * (nodeUB - 485165196 * s) * 1000000 ^ (s - 1))) = false := Bool.eq_false_iff.mpr hb1_20
        simpa only [m, h1, h2, Bool.false_or] using hchk_mC
      have hexSpec := List.any_eq_true.mp hany
      have hspec_all := Classical.choose_spec hexSpec
      set spec := Classical.choose hexSpec
      have hspec_mem : spec ∈ c2Specs3Set := hspec_all.1
      have hspec_ok := hspec_all.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec_ok
      have hsub : spec.2.1 * s < nodeUB := hspec_ok.1
      have hall_mB := hspec_ok.2
      obtain ⟨hc2_pos, htau_lt, hexp_c2, htc_c2, hdual_c2⟩ := c2Specs3Set_valid spec hspec_mem
      have hc2R : (0 : ℝ) < (spec.1 : ℝ) := by exact_mod_cast hc2_pos
      refine ⟨mkProfileAtC hs hpos (spec.1 : ℝ) hc2R hexp_c2 hsub ?_, rfl⟩
      rw [hprod_y (spec.1 : ℝ)]
      obtain ⟨mB, mA, hsum_cards, h2A, h2B⟩ :=
        three_set_poisson_ball_prod_le hs hc2R (by norm_num : (0 : ℝ) < 5 / 2) htau_lt hα hy0 hstep htrim_y hherm_y
      have hmB_le : mB ≤ m := by dsimp [m]; omega
      have hmA_eq : mA = m - mB := by dsimp [m]; omega
      have hchk_mB := List.all_eq_true.mp hall_mB mB (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk_mB
      have hrT0 : theta3 ((5 : ℝ) / 2) ≤ (rTauNum 0 : ℝ) / 1000000 := by
        simpa using theta3_tau_le (u := 0) (by omega)
      have htc_c2' : theta3 (spec.1 : ℝ) ≤ (spec.2.2.1 : ℝ) / 1000000 := by
        simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using htc_c2
      have hdual_c2' : Real.sqrt (Real.pi / (spec.1 : ℝ)) * theta3 (Real.pi ^ 2 / ((5 : ℝ) / 2)) ≤
          (spec.2.2.2 : ℝ) / 1000000 := by
        simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hdual_c2
      have hsc_eq : (1000000 : ℝ) ^ mC * (1000000 : ℝ) ^ mB * (1000000 : ℝ) ^ mA = (1000000 : ℝ) ^ (s - 1) := by
        rw [← pow_add, ← pow_add, hsum_cards]
      have hsc_pos : (0 : ℝ) < (1000000 : ℝ) ^ (s - 1) := by positivity
      rcases hchk_mB with hN2A | hN2B
      · -- Sub-branch 2A
        rw [← hmA_eq, prodIccList_getD rTauNum (by omega)] at hN2A
        have hpk : ∏ k ∈ Finset.Icc 1 mA, theta3 (((5 : ℝ) / 2) * Real.exp (-(k : ℝ) * α)) ≤
            ∏ k ∈ Finset.Icc 1 mA, ((rTauNum k : ℝ) / 1000000) := by
          refine finset_prod_le_prod _ (fun k _ => (theta3_pos (mul_pos (by norm_num) (Real.exp_pos _))).le) fun k hk => ?_
          rw [hexp_pow k]
          have hk' := Finset.mem_Icc.mp hk
          simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using theta3_tau_le (u := k) (by omega)
        have hprod_le : ∏ j ∈ Finset.Ico 1 s, theta3 ((spec.1 : ℝ) * Real.exp (-y j)) ≤
            ((spec.2.2.1 : ℝ) ^ mC * (rTauNum 0 : ℝ) ^ mB * ∏ k ∈ Finset.Icc 1 mA, (rTauNum k : ℝ)) /
              (1000000 : ℝ) ^ (s - 1) := by
          have h1 := h2A.trans (mul_le_mul
            (mul_le_mul (pow_le_pow_left₀ (theta3_pos hc2R).le htc_c2' _)
              (pow_le_pow_left₀ (theta3_pos (by norm_num)).le hrT0 _)
              (pow_nonneg (theta3_pos (by norm_num)).le _) (by positivity))
            hpk (Finset.prod_nonneg fun _ _ => (theta3_pos (mul_pos (by norm_num) (Real.exp_pos _))).le) (by positivity))
          rw [div_pow, div_pow, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel] at h1
          calc ∏ j ∈ Finset.Ico 1 s, theta3 ((spec.1 : ℝ) * Real.exp (-y j))
              ≤ ((spec.2.2.1 : ℝ) ^ mC / (1000000 : ℝ) ^ mC * ((rTauNum 0 : ℝ) ^ mB / (1000000 : ℝ) ^ mB)) *
                  ((∏ k ∈ Finset.Icc 1 mA, (rTauNum k : ℝ)) / (1000000 : ℝ) ^ mA) := h1
            _ = ((spec.2.2.1 : ℝ) ^ mC * (rTauNum 0 : ℝ) ^ mB * ∏ k ∈ Finset.Icc 1 mA, (rTauNum k : ℝ)) /
                  ((1000000 : ℝ) ^ mC * (1000000 : ℝ) ^ mB * (1000000 : ℝ) ^ mA) := by ring
            _ = ((spec.2.2.1 : ℝ) ^ mC * (rTauNum 0 : ℝ) ^ mB * ∏ k ∈ Finset.Icc 1 mA, (rTauNum k : ℝ)) /
                  (1000000 : ℝ) ^ (s - 1) := by rw [hsc_eq]
        have hnatR : ((spec.2.1 * (s - 1) * spec.2.2.1 ^ mC * (rTauNum 0) ^ mB *
            ∏ k ∈ Finset.Icc 1 mA, rTauNum k : Nat) : ℝ) ≤
            ((2 * (nodeUB - spec.2.1 * s) * 1000000 ^ (s - 1) : Nat) : ℝ) := by exact_mod_cast hN2A
        have hdiv := div_le_div_of_nonneg_right hnatR hsc_pos.le
        push_cast at hdiv
        have hcomb := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ (spec.2.1 : ℝ) * ((s - 1 : Nat) : ℝ))
        have hre : (spec.2.1 : ℝ) * ((s - 1 : Nat) : ℝ) *
            (((spec.2.2.1 : ℝ) ^ mC * (rTauNum 0 : ℝ) ^ mB * ∏ k ∈ Finset.Icc 1 mA, (rTauNum k : ℝ)) /
              (1000000 : ℝ) ^ (s - 1)) =
            ((spec.2.1 : ℝ) * ((s - 1 : Nat) : ℝ) * (spec.2.2.1 : ℝ) ^ mC * (rTauNum 0 : ℝ) ^ mB *
              ∏ k ∈ Finset.Icc 1 mA, (rTauNum k : ℝ)) / (1000000 : ℝ) ^ (s - 1) := by ring
        have hrhs : ((2 * (nodeUB - spec.2.1 * s) : Nat) : ℝ) * (1000000 : ℝ) ^ (s - 1) / (1000000 : ℝ) ^ (s - 1) =
            ((2 * (nodeUB - spec.2.1 * s) : Nat) : ℝ) := mul_div_cancel_right₀ _ hsc_pos.ne'
        push_cast at hrhs ⊢
        linarith
      · -- Sub-branch 2B
        rw [← hmA_eq] at hN2B
        let q : Nat := (mC * (mC + 1)) / 2
        have hexp_eq : Real.exp (2 * (s : ℝ) * Real.log (((gNum : Rat) / (gDen : Rat) : Rat) : ℝ) / 2 + (q : ℝ) * α / 2) =
            (((gNum : Rat) / (gDen : Rat) : Rat) : ℝ) ^ s * Real.sqrt (((50 : ℝ) / 37) ^ q) := by
          rw [Real.exp_add]
          have h1 : Real.exp (2 * (s : ℝ) * Real.log (((gNum : Rat) / (gDen : Rat) : Rat) : ℝ) / 2) =
              (((gNum : Rat) / (gDen : Rat) : Rat) : ℝ) ^ s := by
            rw [show 2 * (s : ℝ) * Real.log (((gNum : Rat) / (gDen : Rat) : Rat) : ℝ) / 2 =
              (s : ℝ) * Real.log (((gNum : Rat) / (gDen : Rat) : Rat) : ℝ) by ring,
              ← Real.log_pow, Real.exp_log (pow_pos hGammaR s)]
          have h2 : Real.exp ((q : ℝ) * α / 2) = Real.sqrt (((50 : ℝ) / 37) ^ q) := by
            dsimp [α]
            have hsq : (Real.exp ((q : ℝ) * Real.log ((50 : ℝ) / 37) / 2)) ^ 2 = ((50 : ℝ) / 37) ^ q := by
              rw [← Real.exp_nat_mul, show (2 : ℕ) * ((q : ℝ) * Real.log ((50 : ℝ) / 37) / 2) =
                (q : ℝ) * Real.log ((50 : ℝ) / 37) by push_cast; ring, ← Real.log_pow,
                Real.exp_log (by positivity)]
            rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
          rw [h1, h2]
        have hdf_nn : 0 ≤ Real.sqrt (Real.pi / (spec.1 : ℝ)) * theta3 (Real.pi ^ 2 / ((5 : ℝ) / 2)) :=
          mul_nonneg (Real.sqrt_nonneg _) (theta3_pos (div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num))).le
        have hprod_le : ∏ j ∈ Finset.Ico 1 s, theta3 ((spec.1 : ℝ) * Real.exp (-y j)) ≤
            ((spec.2.2.1 : ℝ) ^ mC * (rTauNum 0 : ℝ) ^ mB * (spec.2.2.2 : ℝ) ^ mA * (gNum : ℝ) ^ s) /
              ((1000000 : ℝ) ^ (s - 1) * (gDen : ℝ) ^ s) * Real.sqrt (((50 : ℝ) / 37) ^ q) := by
          have h1 := h2B.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul
              (mul_le_mul (pow_le_pow_left₀ (theta3_pos hc2R).le htc_c2' _)
                (pow_le_pow_left₀ (theta3_pos (by norm_num)).le hrT0 _)
                (pow_nonneg (theta3_pos (by norm_num)).le _) (by positivity))
              (pow_le_pow_left₀ hdf_nn hdual_c2' _) (pow_nonneg hdf_nn _) (by positivity))
            (Real.exp_pos _).le)
          rw [hexp_eq, div_pow, div_pow, div_pow] at h1
          push_cast at h1
          rw [div_pow] at h1
          calc ∏ j ∈ Finset.Ico 1 s, theta3 ((spec.1 : ℝ) * Real.exp (-y j))
              ≤ ((spec.2.2.1 : ℝ) ^ mC / (1000000 : ℝ) ^ mC * ((rTauNum 0 : ℝ) ^ mB / (1000000 : ℝ) ^ mB)) *
                  ((spec.2.2.2 : ℝ) ^ mA / (1000000 : ℝ) ^ mA) *
                  ((gNum : ℝ) ^ s / (gDen : ℝ) ^ s * Real.sqrt (((50 : ℝ) / 37) ^ q)) := h1
            _ = ((spec.2.2.1 : ℝ) ^ mC * (rTauNum 0 : ℝ) ^ mB * (spec.2.2.2 : ℝ) ^ mA * (gNum : ℝ) ^ s) /
                  (((1000000 : ℝ) ^ mC * (1000000 : ℝ) ^ mB * (1000000 : ℝ) ^ mA) * (gDen : ℝ) ^ s) *
                  Real.sqrt (((50 : ℝ) / 37) ^ q) := by ring
            _ = ((spec.2.2.1 : ℝ) ^ mC * (rTauNum 0 : ℝ) ^ mB * (spec.2.2.2 : ℝ) ^ mA * (gNum : ℝ) ^ s) /
                  ((1000000 : ℝ) ^ (s - 1) * (gDen : ℝ) ^ s) * Real.sqrt (((50 : ℝ) / 37) ^ q) := by rw [hsc_eq]
        let lhs : ℝ := ((spec.2.1 : ℝ) * ((s - 1 : Nat) : ℝ) *
            (spec.2.2.1 : ℝ) ^ mC * (rTauNum 0 : ℝ) ^ mB * (spec.2.2.2 : ℝ) ^ mA * (gNum : ℝ) ^ s) /
            ((1000000 : ℝ) ^ (s - 1) * (gDen : ℝ) ^ s) * Real.sqrt (((50 : ℝ) / 37) ^ q)
        have hcomb : ((spec.2.1 : ℝ) * ((s - 1 : Nat) : ℝ)) *
            ∏ j ∈ Finset.Ico 1 s, theta3 ((spec.1 : ℝ) * Real.exp (-y j)) ≤ lhs := by
          have h := mul_le_mul_of_nonneg_left hprod_le (by positivity : (0 : ℝ) ≤ (spec.2.1 : ℝ) * ((s - 1 : Nat) : ℝ))
          refine h.trans_eq ?_; dsimp only [lhs]; ring
        have hnatR : (((spec.2.1 * (s - 1) * spec.2.2.1 ^ mC * (rTauNum 0) ^ mB *
            spec.2.2.2 ^ mA * gNum ^ s) ^ 2 * 50 ^ q : Nat) : ℝ) ≤
            (((2 * (nodeUB - spec.2.1 * s)) * (2 * (nodeUB - spec.2.1 * s)) *
              (1000000 ^ (s - 1) * 1000000 ^ (s - 1)) * gDen ^ (2 * s) * 37 ^ q : Nat) : ℝ) := by
          exact_mod_cast hN2B
        have hden_pos : (0 : ℝ) < ((1000000 : ℝ) ^ (s - 1) * (gDen : ℝ) ^ s) ^ 2 * (37 : ℝ) ^ q := by
          have : (0 : ℝ) < (gDen : ℝ) := by exact_mod_cast hgDen
          positivity
        have hlhs_sq : lhs ^ 2 ≤ ((2 * (nodeUB - spec.2.1 * s) : Nat) : ℝ) ^ 2 := by
          have hdiv := div_le_div_of_nonneg_right hnatR hden_pos.le
          have hg2 : ((gDen : ℝ) ^ (2 * s)) = ((gDen : ℝ) ^ s) ^ 2 := by rw [← pow_mul, mul_comm]
          have hl : lhs ^ 2 =
              (((spec.2.1 : ℝ) * ((s - 1 : Nat) : ℝ) * (spec.2.2.1 : ℝ) ^ mC * (rTauNum 0 : ℝ) ^ mB *
                (spec.2.2.2 : ℝ) ^ mA * (gNum : ℝ) ^ s) ^ 2 * (50 : ℝ) ^ q) /
              (((1000000 : ℝ) ^ (s - 1) * (gDen : ℝ) ^ s) ^ 2 * (37 : ℝ) ^ q) := by
            dsimp only [lhs]
            rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), div_pow]
            ring
          have hr : (((2 * (nodeUB - spec.2.1 * s) : Nat) : ℝ) * ((2 * (nodeUB - spec.2.1 * s) : Nat) : ℝ) *
              ((1000000 : ℝ) ^ (s - 1) * (1000000 : ℝ) ^ (s - 1)) * (gDen : ℝ) ^ (2 * s) * (37 : ℝ) ^ q) /
              (((1000000 : ℝ) ^ (s - 1) * (gDen : ℝ) ^ s) ^ 2 * (37 : ℝ) ^ q) =
              ((2 * (nodeUB - spec.2.1 * s) : Nat) : ℝ) ^ 2 := by
            rw [hg2]; field_simp [hden_pos.ne']
          rw [hl]
          push_cast at hdiv hr ⊢
          linarith
        have hlhs_le : lhs ≤ ((2 * (nodeUB - spec.2.1 * s) : Nat) : ℝ) := by
          nlinarith [sq_nonneg (((2 * (nodeUB - spec.2.1 * s) : Nat) : ℝ) - lhs),
            (Nat.cast_nonneg (2 * (nodeUB - spec.2.1 * s)) : (0 : ℝ) ≤ ((2 * (nodeUB - spec.2.1 * s) : Nat) : ℝ))]
        exact hcomb.trans hlhs_le

#print axioms chernoffSR_le_telescoping
#print axioms three_set_poisson_ball_prod_le
#print axioms exists_precondProfile3Set

end HermiteSVP.Bkz.Chernoff
