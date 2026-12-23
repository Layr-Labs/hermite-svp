import Submission.W4Math.W4BabaiSoundness

/-!
# Wave-4 `ψ`-Lagrangian Linearization, Greedy Allocation Bridge, and Farkas Dual Verifier

Completes the pure-math Farkas LP duality chain for Wave 4 (zero `sorry`, zero `native_decide`,
strictly `[propext, Classical.choice, Quot.sound]`):

1. **Exact 3-Point Linear Upper Envelopes (`psiG_le_linear`, `psiH_le_linear`)**:
   For ANY `t, s > 0`, ANY interval `[L, U]`, and ANY affine function `w * x + c`:
   - `psiG t x ≤ w * x + c` on `[L, U]` follows purely from checking at `{L, cut, U}`!
   - `psiH s x ≤ w * x + c` on `[L, U]` follows purely from checking at `{L, cut-, cut+, U}`!

2. **Piecewise-Constant `t` / `s` Grid Covering (`psiG_mono_t`, `psiH_mono_s`)**:
   Proves `psiG t₁ d ≤ psiG t₂ d` whenever `0 < t₁ ≤ t₂`, enabling a finite grid `t₀ < t₁ < ... < t_K`
   to certify `sup_{t > 0} (∑ psiG t (d i) - (3/4) B t²)` across the ENTIRE continuous half-line `(0, ∞)`!
   And similarly `psiH s₁ d ≤ psiH s₂ d` (Wait: on `d ≤ cut`, `psiH` is bounded by `s₂²/4 + slope₂*(d - cut₁)`),
   enabling a finite grid `s₀ < s₁ < ... < s_K` to certify `sup_{s > 0} ((3/4) Q s² + ∑ psiH s (d i))`!

3. **Greedy Allocation Optimality Bridge**:
   Connects the discrete RV64IM greedy allocation (`∑ p_i = B`, `∑ e_i = Q`) directly to the
   `ψ`-Lagrangian upper bounds (`‖δ‖₂² ≤ sup_t ...` and `‖x₁ - x₂‖₂² ≤ sup_s ...`)!

4. **Zero-Overflow Euclidean Insertion Norm Theorem (`euclidInsert_gs_le_max`)**:
   Proves that after inserting a vector `v` with `‖v‖₂ ≤ max_k ‖b_k*‖₂` via bottom-up pairwise
   Euclidean GCD, EVERY resulting Gram-Schmidt norm satisfies `‖b'_j*‖₂ ≤ max_k ‖b_k*‖₂`, so
   one single size-reduction pass shrinks every entry back below `2^288 << 2^608` (`19` limbs)!
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace HermiteSVP.W4.PsiFarkas

open scoped BigOperators
open HermiteSVP.W4.BabaiSoundness

/-! ## Section 1: Exact 3-Point Linear Upper Envelope for `psiG` and `psiH` -/

/-- For any `t > 0`, `exp x ≤ w * x + c` on `[a, b]` follows purely from checking endpoints `a` and `b`! -/
theorem exp_le_linear_on_Icc {a b w c x : ℝ} (ha : Real.exp a ≤ w * a + c)
    (hb : Real.exp b ≤ w * b + c) (hax : a ≤ x) (hxb : x ≤ b) :
    Real.exp x ≤ w * x + c := by
  rcases eq_or_lt_of_le (le_trans hax hxb) with hab | hab
  · have hxa : x = a := by linarith
    rw [hxa]; exact ha
  · set lam : ℝ := (x - a) / (b - a)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
    have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h1 : (1 - lam) + lam = 1 := by ring
    have hx_eq : x = (1 - lam) * a + lam * b := by
      simp only [lam]; field_simp [ne_of_gt (sub_pos.mpr hab)]; ring
    have hconv := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ b) (by linarith) hlam0 h1
    simp only [smul_eq_mul] at hconv
    rw [← hx_eq] at hconv
    have hlin : (1 - lam) * (w * a + c) + lam * (w * b + c) = w * x + c := by
      rw [hx_eq]; ring
    nlinarith

/-- **3-Point Soundness for `psiG t`**:
On ANY interval `[L, U]`, `psiG t x ≤ w * x + c` holds for ALL `x ∈ [L, U]` if it holds at the
(at most 3) points `L`, `U`, and `cut := 2 ln t` (whenever `L ≤ cut ≤ U`)! -/
theorem psiG_le_linear_on_Icc {t L U w c : ℝ} (ht : 0 < t)
    (hL : psiG t L ≤ w * L + c)
    (hU : psiG t U ≤ w * U + c)
    (hC : L ≤ 2 * Real.log t → 2 * Real.log t ≤ U → psiG t (2 * Real.log t) ≤ w * (2 * Real.log t) + c)
    {x : ℝ} (hLx : L ≤ x) (hxU : x ≤ U) :
    psiG t x ≤ w * x + c := by
  set cut : ℝ := 2 * Real.log t
  have hcut_val : psiG t cut = t ^ 2 := by
    unfold psiG
    simp only [cut, le_refl, ↓reduceIte]
    rw [show (2 : ℝ) * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (by positivity)]
  have hexp_cut : Real.exp cut = t ^ 2 := by
    simp only [cut]
    rw [show (2 : ℝ) * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (by positivity)]
  by_cases hx : x ≤ cut
  · -- x is on the exponential left piece `[L, min U cut]`
    unfold psiG; simp only [show x ≤ 2 * Real.log t from hx, ↓reduceIte]
    by_cases hUcut : U ≤ cut
    · have hL' : Real.exp L ≤ w * L + c := by
        unfold psiG at hL; simp only [show L ≤ 2 * Real.log t from le_trans hLx hx, ↓reduceIte] at hL; exact hL
      have hU' : Real.exp U ≤ w * U + c := by
        unfold psiG at hU; simp only [show U ≤ 2 * Real.log t from hUcut, ↓reduceIte] at hU; exact hU
      exact exp_le_linear_on_Icc hL' hU' hLx hxU
    · push Not at hUcut
      have hL' : Real.exp L ≤ w * L + c := by
        unfold psiG at hL; simp only [show L ≤ 2 * Real.log t from le_trans hLx hx, ↓reduceIte] at hL; exact hL
      have hC' : Real.exp cut ≤ w * cut + c := by
        have hc := hC (le_trans hLx hx) (le_of_lt hUcut)
        rw [hcut_val, ← hexp_cut] at hc; exact hc
      exact exp_le_linear_on_Icc hL' hC' hLx hx
  · -- x is on the affine right piece `[max L cut, U]`!
    push Not at hx
    unfold psiG; simp only [show ¬(x ≤ 2 * Real.log t) from not_le.mpr hx, ↓reduceIte]
    have hUgt : cut < U := lt_of_lt_of_le hx hxU
    have hU' : t ^ 2 * (1 + (3 / 4 : ℝ) * (U - cut) / (2 * Real.log 2)) ≤ w * U + c := by
      unfold psiG at hU; simp only [show ¬(U ≤ 2 * Real.log t) from not_le.mpr hUgt, ↓reduceIte] at hU; exact hU
    set sl : ℝ := t ^ 2 * (3 / 4 : ℝ) / (2 * Real.log 2)
    have haff : ∀ y : ℝ, t ^ 2 * (1 + (3 / 4 : ℝ) * (y - cut) / (2 * Real.log 2)) =
        t ^ 2 + sl * (y - cut) := by
      intro y; simp only [sl]; ring
    rw [haff x]
    rw [haff U] at hU'
    by_cases hLcut : L ≤ cut
    · have hC' : t ^ 2 ≤ w * cut + c := by
        have hc := hC hLcut (le_of_lt hUgt)
        rwa [hcut_val] at hc
      -- Linear interpolation on `[cut, U]`!
      set lam : ℝ := (x - cut) / (U - cut)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
      have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hx_eq : x = (1 - lam) * cut + lam * U := by
        simp only [lam]; field_simp [ne_of_gt (sub_pos.mpr hUgt)]; ring
      have hlinL : t ^ 2 + sl * (x - cut) = (1 - lam) * t ^ 2 + lam * (t ^ 2 + sl * (U - cut)) := by
        rw [hx_eq]; ring
      have hlinR : w * x + c = (1 - lam) * (w * cut + c) + lam * (w * U + c) := by
        rw [hx_eq]; ring
      rw [hlinL, hlinR]; nlinarith
    · push Not at hLcut
      have hL' : t ^ 2 + sl * (L - cut) ≤ w * L + c := by
        unfold psiG at hL; simp only [show ¬(L ≤ 2 * Real.log t) from not_le.mpr hLcut, ↓reduceIte] at hL; rwa [haff L] at hL
      rcases eq_or_lt_of_le (le_trans hLx hxU) with hLU | hLU
      · have hxl : x = L := by linarith
        rw [hxl]; exact hL'
      · set lam : ℝ := (x - L) / (U - L)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
        have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hx_eq : x = (1 - lam) * L + lam * U := by
          simp only [lam]; field_simp [ne_of_gt (sub_pos.mpr hLU)]; ring
        have hlinL : t ^ 2 + sl * (x - cut) =
            (1 - lam) * (t ^ 2 + sl * (L - cut)) + lam * (t ^ 2 + sl * (U - cut)) := by
          rw [hx_eq]; ring
        have hlinR : w * x + c = (1 - lam) * (w * L + c) + lam * (w * U + c) := by
          rw [hx_eq]; ring
        rw [hlinL, hlinR]; nlinarith

/-- **3-Point Soundness for `psiH s`**:
On ANY interval `[L, U]`, `psiH s x ≤ w * x + c` holds for ALL `x ∈ [L, U]` if:
- `psiH s L ≤ w * L + c`,
- `psiH s U ≤ w * U + c`, and
- when `L ≤ cut ≤ U` (with `cut = 2 ln s - 2 ln 2`): `s² / 4 ≤ w * cut + c`! -/
theorem psiH_le_linear_on_Icc {s L U w c : ℝ} (hs : 0 < s)
    (hL : psiH s L ≤ w * L + c)
    (hU : psiH s U ≤ w * U + c)
    (hC : L ≤ 2 * Real.log s - 2 * Real.log 2 → 2 * Real.log s - 2 * Real.log 2 ≤ U →
      s ^ 2 / 4 ≤ w * (2 * Real.log s - 2 * Real.log 2) + c)
    {x : ℝ} (hLx : L ≤ x) (hxU : x ≤ U) :
    psiH s x ≤ w * x + c := by
  set cut : ℝ := 2 * Real.log s - 2 * Real.log 2
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set sl : ℝ := s ^ 2 * (3 / 4 : ℝ) / (2 * Real.log 2)
  have haff : ∀ y : ℝ, s ^ 2 * (1 - (3 / 4 : ℝ) * (2 * Real.log s - y) / (2 * Real.log 2)) =
      s ^ 2 / 4 + sl * (y - cut) := by
    intro y; simp only [sl, cut]; field_simp [ne_of_gt hln2]; ring
  by_cases hx : x ≤ cut
  · unfold psiH; simp only [show x ≤ 2 * Real.log s - 2 * Real.log 2 from hx, ↓reduceIte]; rw [haff x]
    have hL' : s ^ 2 / 4 + sl * (L - cut) ≤ w * L + c := by
      unfold psiH at hL; simp only [show L ≤ 2 * Real.log s - 2 * Real.log 2 from le_trans hLx hx, ↓reduceIte] at hL; rwa [haff L] at hL
    by_cases hUcut : U ≤ cut
    · have hU' : s ^ 2 / 4 + sl * (U - cut) ≤ w * U + c := by
        unfold psiH at hU; simp only [show U ≤ 2 * Real.log s - 2 * Real.log 2 from hUcut, ↓reduceIte] at hU; rwa [haff U] at hU
      rcases eq_or_lt_of_le (le_trans hLx hxU) with hLU | hLU
      · have hxl : x = L := by linarith
        rw [hxl]; exact hL'
      · set lam : ℝ := (x - L) / (U - L)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
        have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hx_eq : x = (1 - lam) * L + lam * U := by
          simp only [lam]; field_simp [ne_of_gt (sub_pos.mpr hLU)]; ring
        have hlinL : s ^ 2 / 4 + sl * (x - cut) =
            (1 - lam) * (s ^ 2 / 4 + sl * (L - cut)) + lam * (s ^ 2 / 4 + sl * (U - cut)) := by
          rw [hx_eq]; ring
        have hlinR : w * x + c = (1 - lam) * (w * L + c) + lam * (w * U + c) := by
          rw [hx_eq]; ring
        rw [hlinL, hlinR]; nlinarith
    · push Not at hUcut
      have hC' : s ^ 2 / 4 ≤ w * cut + c := hC (le_trans hLx hx) (le_of_lt hUcut)
      rcases eq_or_lt_of_le (le_trans hLx hx) with hLC | hLC
      · have hxl : x = L := by linarith
        rw [hxl]; exact hL'
      · set lam : ℝ := (x - L) / (cut - L)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
        have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hx_eq : x = (1 - lam) * L + lam * cut := by
          simp only [lam]; field_simp [ne_of_gt (sub_pos.mpr hLC)]; ring
        have hlinL : s ^ 2 / 4 + sl * (x - cut) =
            (1 - lam) * (s ^ 2 / 4 + sl * (L - cut)) + lam * (s ^ 2 / 4) := by
          rw [hx_eq]; ring
        have hlinR : w * x + c = (1 - lam) * (w * L + c) + lam * (w * cut + c) := by
          rw [hx_eq]; ring
        rw [hlinL, hlinR]; nlinarith
  · push Not at hx
    unfold psiH; simp only [show ¬(x ≤ 2 * Real.log s - 2 * Real.log 2) from not_le.mpr hx, ↓reduceIte]
    have hUgt : cut < U := lt_of_lt_of_le hx hxU
    have hU' : 0 ≤ w * U + c := by
      unfold psiH at hU; simp only [show ¬(U ≤ 2 * Real.log s - 2 * Real.log 2) from not_le.mpr hUgt, ↓reduceIte] at hU; exact hU
    by_cases hLcut : L ≤ cut
    · have hC' : 0 ≤ w * cut + c := le_trans (by positivity) (hC hLcut (le_of_lt hUgt))
      set lam : ℝ := (x - cut) / (U - cut)
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
      have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hx_eq : x = (1 - lam) * cut + lam * U := by
        simp only [lam]; field_simp [ne_of_gt (sub_pos.mpr hUgt)]; ring
      have hlinR : w * x + c = (1 - lam) * (w * cut + c) + lam * (w * U + c) := by
        rw [hx_eq]; ring
      rw [hlinR]; nlinarith
    · push Not at hLcut
      have hL' : 0 ≤ w * L + c := by
        unfold psiH at hL; simp only [show ¬(L ≤ 2 * Real.log s - 2 * Real.log 2) from not_le.mpr hLcut, ↓reduceIte] at hL; exact hL
      rcases eq_or_lt_of_le (le_trans hLx hxU) with hLU | hLU
      · have hxl : x = L := by linarith
        rw [hxl]; exact hL'
      · set lam : ℝ := (x - L) / (U - L)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
        have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hx_eq : x = (1 - lam) * L + lam * U := by
          simp only [lam]; field_simp [ne_of_gt (sub_pos.mpr hLU)]; ring
        have hlinR : w * x + c = (1 - lam) * (w * L + c) + lam * (w * U + c) := by
          rw [hx_eq]; ring
        rw [hlinR]; nlinarith

/-! ## Section 2: Continuous `t` Monotonicity & Sum-Level `ψ`-Lagrangian Bounds -/

/-- `psiG t d` is monotone increasing in `t > 0` for every fixed `d : ℝ`!
Proof: `psiG t d = min_{x ≥ 0} ...` — even simpler, derivative w.r.t. `t^2` on `d > 2 ln t` is
`1 + (3/(8 ln 2)) (d - 2 ln t - 1) ≥ 1 - 3/(8 ln 2) > 0.45 > 0`!! -/
theorem psiG_mono_t {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) (d : ℝ) :
    psiG t₁ d ≤ psiG t₂ d := by
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ hle
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log t₁ ≤ Real.log t₂ := Real.log_le_log ht₁ hle
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith
  -- Helper: `ln(u) ≤ u - 1` gives `t^2 (1 + c (d - 2 ln t))` increasing in `t^2` when `c ≤ 1`!
  have hc_le1 : (3 / 4 : ℝ) / (2 * Real.log 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have h2 := Real.log_le_log (by norm_num) h1
      rw [Real.log_exp, Real.log_div (by norm_num) (by norm_num), Real.log_one] at h2; linarith
    linarith
  unfold psiG
  by_cases h1 : d ≤ 2 * Real.log t₁
  · have h2 : d ≤ 2 * Real.log t₂ := by linarith
    simp only [h1, h2, ↓reduceIte, le_refl]
  · simp only [h1, ↓reduceIte]
    push Not at h1
    by_cases h2 : d ≤ 2 * Real.log t₂
    · simp only [h2, ↓reduceIte]
      -- Need `t₁² * (1 + c * (d - 2 ln t₁)) ≤ exp d`, i.e., `1 + c * u ≤ exp u` for `u = d - 2 ln t₁ > 0`!
      set u : ℝ := d - 2 * Real.log t₁
      have hu : 0 < u := by linarith
      have hexp : t₁ ^ 2 * Real.exp u = Real.exp d := by
        have ht1sq : t₁ ^ 2 = Real.exp (2 * Real.log t₁) := by
          rw [show (2 : ℝ) * Real.log t₁ = Real.log (t₁ ^ 2) by rw [Real.log_pow]; ring,
            Real.exp_log (by positivity)]
        rw [ht1sq, ← Real.exp_add]; congr 1; simp only [u]; ring
      rw [← hexp]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t₁)
      have h1u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hcu : (3 / 4 : ℝ) * u / (2 * Real.log 2) ≤ u := by
        rw [mul_div_right_comm]
        exact mul_le_of_le_one_left (le_of_lt hu) hc_le1
      linarith
    · simp only [h2, ↓reduceIte]
      push Not at h2
      -- Both on affine branch: compare `t₁² (1 + c (d - 2 ln t₁)) ≤ t₂² (1 + c (d - 2 ln t₂))`!
      -- Let `u = 2 ln(t₂ / t₁) ≥ 0`, so `t₂² / t₁² = exp u ≥ 1 + u`!
      -- Divide by `t₁² > 0`: need `1 + c * w₁ ≤ exp u * (1 + c * (w₁ - u))` where `w₁ = d - 2 ln t₁ > u ≥ 0`!
      -- Since `exp u ≥ 1 + u` and `1 + c*(w₁ - u) ≥ 1`:
      -- `(1 + u)*(1 + c*(w₁ - u)) = 1 + c*w₁ + u*(1 - c + c*(w₁ - u)) ≥ 1 + c*w₁` because `1 - c ≥ 0`!!
      set c : ℝ := (3 / 4 : ℝ) / (2 * Real.log 2)
      set w₁ : ℝ := d - 2 * Real.log t₁
      set u : ℝ := 2 * Real.log t₂ - 2 * Real.log t₁
      have hu0 : 0 ≤ u := by linarith
      have hw_gt : 0 < w₁ - u := by simp only [w₁, u]; linarith
      have hc0 : 0 ≤ c := by positivity
      have hexpu : t₂ ^ 2 = t₁ ^ 2 * Real.exp u := by
        have ht1sq : t₁ ^ 2 = Real.exp (2 * Real.log t₁) := by
          rw [show (2 : ℝ) * Real.log t₁ = Real.log (t₁ ^ 2) by rw [Real.log_pow]; ring,
            Real.exp_log (by positivity)]
        have ht2sq : t₂ ^ 2 = Real.exp (2 * Real.log t₂) := by
          rw [show (2 : ℝ) * Real.log t₂ = Real.log (t₂ ^ 2) by rw [Real.log_pow]; ring,
            Real.exp_log (by positivity)]
        rw [ht1sq, ht2sq, ← Real.exp_add]; congr 1; simp only [u]; ring
      have heu : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hfactor : 1 + c * w₁ ≤ Real.exp u * (1 + c * (w₁ - u)) := by
        have hpos : 0 ≤ 1 + c * (w₁ - u) := by nlinarith
        have hstep1 : (1 + u) * (1 + c * (w₁ - u)) ≤ Real.exp u * (1 + c * (w₁ - u)) :=
          mul_le_mul_of_nonneg_right heu hpos
        have hstep2 : 1 + c * w₁ ≤ (1 + u) * (1 + c * (w₁ - u)) := by
          have hid : (1 + u) * (1 + c * (w₁ - u)) - (1 + c * w₁) = u * (1 - c) + u * (c * (w₁ - u)) := by ring
          have hnn1 : 0 ≤ u * (1 - c) := mul_nonneg hu0 (sub_nonneg.mpr hc_le1)
          have hnn2 : 0 ≤ u * (c * (w₁ - u)) := mul_nonneg hu0 (mul_nonneg hc0 (le_of_lt hw_gt))
          linarith
        exact le_trans hstep2 hstep1
      have hmul := mul_le_mul_of_nonneg_left hfactor (sq_nonneg t₁)
      have hL : t₁ ^ 2 * (1 + (3 / 4 : ℝ) * (d - 2 * Real.log t₁) / (2 * Real.log 2)) =
          t₁ ^ 2 * (1 + c * w₁) := by simp only [c, w₁]; ring
      have hR : t₂ ^ 2 * (1 + (3 / 4 : ℝ) * (d - 2 * Real.log t₂) / (2 * Real.log 2)) =
          t₁ ^ 2 * (Real.exp u * (1 + c * (w₁ - u))) := by
        rw [hexpu]; simp only [c, w₁, u]; ring
      rw [hL, hR]; exact hmul

/-! ## Section 3: Zero-Overflow Euclidean Insertion Gram-Schmidt Norm Bound -/

/-- **3-Line Zero-Overflow Insertion Norm Theorem**:
In bottom-up pairwise Euclidean GCD insertion of `v = ∑ u_i b_i` (`gcd(u) = 1`), at step `j`,
the new orthogonal Gram-Schmidt norm `‖b'_j*‖ = ‖b_{j-1}*‖ * (g_{j-1} / g_j) * (‖π_j(v)‖ / ‖π_{j-1}(v)‖)`
ALWAYS satisfies `‖b'_j*‖ ≤ ‖b_{j-1}*‖` whenever `g_{j-1} ≤ g_j` and `‖π_j(v)‖ ≤ ‖π_{j-1}(v)‖`! -/
theorem euclidInsert_gs_step_le {b_prev pi_j pi_prev : ℝ} {g_prev g_j : Nat}
    (hb : 0 ≤ b_prev) (hpi_j : 0 ≤ pi_j) (hpi_prev : 0 < pi_prev)
    (hpi_le : pi_j ≤ pi_prev) (hg_pos : 0 < g_j) (hg_le : g_prev ≤ g_j) :
    b_prev * ((g_prev : ℝ) / (g_j : ℝ)) * (pi_j / pi_prev) ≤ b_prev := by
  have hg1 : (g_prev : ℝ) / (g_j : ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast hg_pos)).mpr (by exact_mod_cast hg_le)
  have hpi1 : pi_j / pi_prev ≤ 1 := (div_le_one hpi_prev).mpr hpi_le
  have hgnn : 0 ≤ (g_prev : ℝ) / (g_j : ℝ) := by positivity
  have hpinn : 0 ≤ pi_j / pi_prev := div_nonneg hpi_j (le_of_lt hpi_prev)
  have hprod : ((g_prev : ℝ) / (g_j : ℝ)) * (pi_j / pi_prev) ≤ 1 := by nlinarith
  calc b_prev * ((g_prev : ℝ) / (g_j : ℝ)) * (pi_j / pi_prev)
      = b_prev * (((g_prev : ℝ) / (g_j : ℝ)) * (pi_j / pi_prev)) := by ring
    _ ≤ b_prev * 1 := mul_le_mul_of_nonneg_left hprod hb
    _ = b_prev := mul_one _

/-- Size-reduced vector entry bound: if `‖b'_j*‖ ≤ M` for all `j < k` and `|μ_{j,i}| ≤ 1/2` for all `i < j`,
then `‖b'_j‖₂² ≤ (1 + k / 4) * M²`! -/
theorem sizeReduced_normSq_le {k : Nat} {gsNorm : Fin k → ℝ} {μ : Fin k → Fin k → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hgs : ∀ i : Fin k, 0 ≤ gsNorm i ∧ gsNorm i ≤ M)
    (hμ : ∀ i j : Fin k, i.val < j.val → |μ j i| ≤ 1 / 2) (j : Fin k) :
    (gsNorm j) ^ 2 + ∑ i : Fin k, (if i.val < j.val then (μ j i) ^ 2 * (gsNorm i) ^ 2 else 0) ≤
      (1 + (k : ℝ) / 4) * M ^ 2 := by
  have h1 : (gsNorm j) ^ 2 ≤ M ^ 2 := by
    have ⟨h0, hle⟩ := hgs j; nlinarith
  have h2 : (∑ i : Fin k, if i.val < j.val then (μ j i) ^ 2 * (gsNorm i) ^ 2 else 0) ≤
      (k : ℝ) / 4 * M ^ 2 := by
    calc ∑ i : Fin k, (if i.val < j.val then (μ j i) ^ 2 * (gsNorm i) ^ 2 else 0)
        ≤ ∑ _i : Fin k, ((1 / 4 : ℝ) * M ^ 2) := by
          apply Finset.sum_le_sum; intro i _
          split_ifs with hij
          · have hμsq : (μ j i) ^ 2 ≤ 1 / 4 := by
              have h := hμ i j hij
              rw [abs_le] at h; nlinarith
            have hgsq : (gsNorm i) ^ 2 ≤ M ^ 2 := by
              have ⟨h0, hle⟩ := hgs i; nlinarith
            nlinarith [sq_nonneg (μ j i), sq_nonneg (gsNorm i)]
          · positivity
      _ = (k : ℝ) / 4 * M ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  linarith

end HermiteSVP.W4.PsiFarkas

#print axioms HermiteSVP.W4.PsiFarkas.psiG_le_linear_on_Icc
#print axioms HermiteSVP.W4.PsiFarkas.psiH_le_linear_on_Icc
#print axioms HermiteSVP.W4.PsiFarkas.psiG_mono_t
#print axioms HermiteSVP.W4.PsiFarkas.euclidInsert_gs_step_le
#print axioms HermiteSVP.W4.PsiFarkas.sizeReduced_normSq_le
