import Submission.W4Math.W4BabaiSoundness
import Submission.W4Math.W4PsiFarkas
import Mathlib.Tactic

/-!
# Wave-4 `O(m)` Difference-Array Farkas Dual Verifier & Continuous `ψ`-Grid Soundness

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.

Provides:
1. Exact `psiH` `s`-interval monotonicity & 3-candidate box linear envelopes (`psiH_le_box_*`),
   matching `psiG_mono_t` & `psiG_le_linear_on_Icc` from `W4PsiFarkas.lean`.
2. Exact greedy stopping-threshold theorems (`greedyP_lagrangian_le`, `greedyE_lagrangian_le`)
   turning greedy `(p_i, e_i)` allocations into `∑ psiG t d_i - (3/4) t² B` and
   `∑ psiH s d_i + (3/4) s² E` with ZERO `+1` rounding loss.
3. Pure-integer `O(m + |terms|)` difference-array Farkas dual checker `checkFarkasLinear`
   covering all 7 Wave-4 polytope constraint families (`lllStep`, `prefixLB`, `prefixUB`,
   `primalBlk`, `dualBlk`, `stepIBound`, `d0Lower`) with soundness proved via discrete
   Abel summation (`checkFarkasLinear_sound`).
4. Continuous `t`-grid and `s`-grid covering theorems (`w4_dl_bound_of_tGrid`,
   `w4_dx_bound_of_sGrid`) proving worst-case `‖δ‖₂ ≤ Δ_L` and `‖x₁ - x₂‖₂ ≤ Δ_X` across
   the entire continuous threshold domain.
-/

namespace HermiteSVP.W4.FarkasVerifier

open HermiteSVP.W4.BabaiSoundness
open HermiteSVP.W4.PsiFarkas
open scoped BigOperators

/-! ## Section 1: `psiH` `s`-Interval Monotonicity & Box Linear Upper Envelopes -/

theorem two_log_two_lt_three : 2 * Real.log 2 < 3 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have h2 : (4 : ℝ) < Real.exp 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ < Real.exp 1 * Real.exp 1 := mul_lt_mul'' h1 h1 (by norm_num) (by norm_num)
      _ = Real.exp (1 + 1) := (Real.exp_add 1 1).symm
      _ = Real.exp 2 := by norm_num
  have h3 : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact h2
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
  linarith

theorem psiH_le_quarter_sq {s : ℝ} (hs : 0 < s) (d : ℝ) :
    psiH s d ≤ (1 / 4 : ℝ) * s ^ 2 := by
  unfold psiH
  split_ifs with hd
  · have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hge1 : 1 ≤ (2 * Real.log s - d) / (2 * Real.log 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]
      linarith
    have hmd : (3 / 4 : ℝ) * (2 * Real.log s - d) / (2 * Real.log 2) =
        (3 / 4 : ℝ) * ((2 * Real.log s - d) / (2 * Real.log 2)) := by ring
    rw [hmd]
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith
  · positivity

theorem psiH_eq_zero_of_gt {s d : ℝ} (hd : 2 * Real.log s - 2 * Real.log 2 < d) :
    psiH s d = 0 := by
  unfold psiH
  rw [if_neg (not_le.mpr hd)]

/-- **Exact `s`-monotonicity of `psiH` on the active region**:
for `0 < s₁ ≤ s₂` and `d ≤ 2 ln s₁ - 2 ln 2`, `psiH s₂ d ≤ psiH s₁ d`.
Elementary zero-calculus proof via `1 - e^{-x} ≤ x ≤ (3 / (2 ln 2)) x`! -/
theorem psiH_anti_s {s₁ s₂ d : ℝ} (hs₁ : 0 < s₁) (h12 : s₁ ≤ s₂)
    (hd : d ≤ 2 * Real.log s₁ - 2 * Real.log 2) :
    psiH s₂ d ≤ psiH s₁ d := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ h12
  have hlog12 : Real.log s₁ ≤ Real.log s₂ := Real.log_le_log hs₁ h12
  have hd2 : d ≤ 2 * Real.log s₂ - 2 * Real.log 2 := by linarith
  unfold psiH
  rw [if_pos hd2, if_pos hd]
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2ln2_pos : 0 < 2 * Real.log 2 := by positivity
  set r : ℝ := s₂ / s₁
  have hr1 : 1 ≤ r := (one_le_div hs₁).mpr h12
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr1
  have hs₂_eq : s₂ = r * s₁ := (div_mul_cancel₀ s₂ (ne_of_gt hs₁)).symm
  have hlog_r : Real.log s₂ = Real.log s₁ + Real.log r := by
    rw [hs₂_eq, Real.log_mul (ne_of_gt hr_pos) (ne_of_gt hs₁), add_comm]
  set u₀ : ℝ := (2 * Real.log s₁ - d) / (2 * Real.log 2)
  have hu₀ : 1 ≤ u₀ := by
    rw [le_div_iff₀ h2ln2_pos]; linarith
  have hsplit : (2 * Real.log s₂ - d) / (2 * Real.log 2) = u₀ + Real.log r / Real.log 2 := by
    rw [hlog_r]; simp only [u₀]; field_simp; ring
  have hmd1 : (3 / 4 : ℝ) * (2 * Real.log s₂ - d) / (2 * Real.log 2) =
      (3 / 4 : ℝ) * ((2 * Real.log s₂ - d) / (2 * Real.log 2)) := by ring
  have hmd2 : (3 / 4 : ℝ) * (2 * Real.log s₁ - d) / (2 * Real.log 2) =
      (3 / 4 : ℝ) * ((2 * Real.log s₁ - d) / (2 * Real.log 2)) := by ring
  rw [hmd1, hmd2, hsplit, hs₂_eq]
  -- Suffices: r^2 * (1 - 3/4 * (u₀ + log r / log 2)) ≤ 1 - 3/4 * u₀
  have hcore : r ^ 2 * (1 - (3 / 4 : ℝ) * (u₀ + Real.log r / Real.log 2)) ≤
      1 - (3 / 4 : ℝ) * u₀ := by
    have hlogr_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
    set x : ℝ := 2 * Real.log r
    have hx_nn : 0 ≤ x := by positivity
    have hexp_neg : Real.exp (-x) = (r ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      congr 1
      have : x = Real.log (r ^ 2) := by rw [Real.log_pow]; ring
      rw [this, Real.exp_log (by positivity)]
    have h1_sub : 1 - (r ^ 2)⁻¹ ≤ x := by
      have h := Real.add_one_le_exp (-x)
      rw [hexp_neg] at h
      linarith
    have hr2_pos : 0 < r ^ 2 := by positivity
    have hmul : r ^ 2 - 1 ≤ r ^ 2 * x := by
      have h := mul_le_mul_of_nonneg_left h1_sub (le_of_lt hr2_pos)
      have hne : r ^ 2 ≠ 0 := ne_of_gt hr2_pos
      have hlhs : r ^ 2 * (1 - (r ^ 2)⁻¹) = r ^ 2 - 1 := by field_simp
      linarith
    have hcoeff : (1 / 4 : ℝ) * x ≤ (3 / 4 : ℝ) * (Real.log r / Real.log 2) := by
      have hlt3 := two_log_two_lt_three
      have h1 : (2 * Real.log 2) * Real.log r ≤ 3 * Real.log r :=
        mul_le_mul_of_nonneg_right (le_of_lt hlt3) hlogr_nn
      have h2 : Real.log r ≤ (3 / 2 : ℝ) * (Real.log r / Real.log 2) := by
        rw [mul_div_assoc', le_div_iff₀ hln2]
        linarith
      simp only [x]
      linarith
    have hstep1 : (1 / 4 : ℝ) * (r ^ 2 - 1) ≤ r ^ 2 * ((3 / 4 : ℝ) * (Real.log r / Real.log 2)) := by
      calc (1 / 4 : ℝ) * (r ^ 2 - 1)
          ≤ (1 / 4 : ℝ) * (r ^ 2 * x) := by linarith
        _ = r ^ 2 * ((1 / 4 : ℝ) * x) := by ring
        _ ≤ r ^ 2 * ((3 / 4 : ℝ) * (Real.log r / Real.log 2)) :=
            mul_le_mul_of_nonneg_left hcoeff (le_of_lt hr2_pos)
    have hr2_ge1 : 0 ≤ r ^ 2 - 1 := by nlinarith
    have hu_le : (r ^ 2 - 1) * (1 - (3 / 4 : ℝ) * u₀) ≤ (1 / 4 : ℝ) * (r ^ 2 - 1) := by
      nlinarith
    linarith
  have hs₁2_nn : 0 ≤ s₁ ^ 2 := sq_nonneg s₁
  calc (r * s₁) ^ 2 * (1 - (3 / 4 : ℝ) * (u₀ + Real.log r / Real.log 2))
      = s₁ ^ 2 * (r ^ 2 * (1 - (3 / 4 : ℝ) * (u₀ + Real.log r / Real.log 2))) := by ring
    _ ≤ s₁ ^ 2 * (1 - (3 / 4 : ℝ) * u₀) := mul_le_mul_of_nonneg_left hcore hs₁2_nn
    _ = s₁ ^ 2 * (1 - (3 / 4 : ℝ) * ((2 * Real.log s₁ - d) / (2 * Real.log 2))) := by
        simp only [u₀]

/-- **Box linear upper envelope A** (valid for ALL `s ∈ [s_lo, s_hi]` and ALL `d ∈ ℝ`!): -/
theorem psiH_le_box_candA {s_lo s_hi s d : ℝ} (hlo : 0 < s_lo) (h1 : s_lo ≤ s) (h2 : s ≤ s_hi) :
    let slope : ℝ := (3 / 4 : ℝ) * s_lo ^ 2 / (2 * Real.log 2)
    let cut_lo : ℝ := 2 * Real.log s_lo - 2 * Real.log 2
    psiH s d ≤ slope * d + ((1 / 4 : ℝ) * s_hi ^ 2 - slope * cut_lo) := by
  intro slope cut_lo
  have hs : 0 < s := lt_of_lt_of_le hlo h1
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hslope_nn : 0 ≤ slope := by positivity
  by_cases hd : d ≤ cut_lo
  · have hanti := psiH_anti_s hlo h1 hd
    have hval : psiH s_lo d = slope * d + ((1 / 4 : ℝ) * s_lo ^ 2 - slope * cut_lo) := by
      unfold psiH
      rw [if_pos hd]
      simp only [slope, cut_lo]
      have hne : (2 * Real.log 2) ≠ 0 := by positivity
      field_simp
      ring
    have hsq : s_lo ^ 2 ≤ s_hi ^ 2 := by nlinarith
    linarith
  · have hle := psiH_le_quarter_sq hs d
    have hge : cut_lo ≤ d := le_of_not_ge hd
    have hmul : slope * cut_lo ≤ slope * d := mul_le_mul_of_nonneg_left hge hslope_nn
    have hsq : s ^ 2 ≤ s_hi ^ 2 := by nlinarith
    linarith

/-- **Box linear upper envelope B (zero on right)**: if `2 ln(s_hi/2) < L ≤ d`, `psiH s d = 0`. -/
theorem psiH_le_box_zero {s_lo s_hi s L d : ℝ} (hlo : 0 < s_lo) (h1 : s_lo ≤ s) (h2 : s ≤ s_hi)
    (hL : 2 * Real.log s_hi - 2 * Real.log 2 < L) (hd : L ≤ d) :
    psiH s d ≤ 0 := by
  have hs : 0 < s := lt_of_lt_of_le hlo h1
  have hlog : Real.log s ≤ Real.log s_hi := Real.log_le_log hs h2
  rw [psiH_eq_zero_of_gt (by linarith)]

/-- **Box linear upper envelope C (downward chord)**: for `U > cut_hi` and `d ≤ U`. -/
theorem psiH_le_box_chord {s_lo s_hi s U d : ℝ} (hlo : 0 < s_lo) (h1 : s_lo ≤ s) (h2 : s ≤ s_hi)
    (hU : 2 * Real.log s_hi - 2 * Real.log 2 < U) (hd : d ≤ U) :
    let cut_hi : ℝ := 2 * Real.log s_hi - 2 * Real.log 2
    let w : ℝ := -((1 / 4 : ℝ) * s_hi ^ 2) / (U - cut_hi)
    psiH s d ≤ w * d + ((1 / 4 : ℝ) * s_hi ^ 2 * U / (U - cut_hi)) := by
  intro cut_hi w
  have hs : 0 < s := lt_of_lt_of_le hlo h1
  have hhi : 0 < s_hi := lt_of_lt_of_le hs h2
  have hden : 0 < U - cut_hi := sub_pos.mpr hU
  have hline_eq : w * d + ((1 / 4 : ℝ) * s_hi ^ 2 * U / (U - cut_hi)) =
      (1 / 4 : ℝ) * s_hi ^ 2 * ((U - d) / (U - cut_hi)) := by
    simp only [w]; field_simp; ring
  rw [hline_eq]
  by_cases hcut : d ≤ cut_hi
  · have hq := psiH_le_quarter_sq hs d
    have hsq : s ^ 2 ≤ s_hi ^ 2 := by nlinarith
    have hfrac : 1 ≤ (U - d) / (U - cut_hi) := (one_le_div hden).mpr (by linarith)
    have hnn : 0 ≤ (1 / 4 : ℝ) * s_hi ^ 2 := by positivity
    nlinarith
  · have hlog : Real.log s ≤ Real.log s_hi := Real.log_le_log hs h2
    rw [psiH_eq_zero_of_gt (by linarith)]
    have hfrac : 0 ≤ (U - d) / (U - cut_hi) := div_nonneg (by linarith) (le_of_lt hden)
    have hnn : 0 ≤ (1 / 4 : ℝ) * s_hi ^ 2 := by positivity
    exact mul_nonneg hnn hfrac

/-! ## Section 2: Exact Greedy Stopping-Threshold `ψ`-Lagrangian Bounds -/

private theorem four_rpow_chord_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (4 : ℝ) ^ (u - 1) + (3 / 4 : ℝ) * (1 - u) ≤ 1 := by
  have hconv := convexOn_rpow_left (b := (4 : ℝ)) (by norm_num : (0 : ℝ) < 4)
  have h := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ))
    (sub_nonneg.mpr hu1) hu0 (by ring : (1 - u) + u = 1)
  simp only [smul_eq_mul] at h
  have hexp : (1 - u) * (-1 : ℝ) + u * 0 = u - 1 := by ring
  rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_one, Real.rpow_zero] at h
  linarith

/-- **Exact Greedy `p`-Allocation `ψ_G` Bound (ZERO `+1` rounding loss!)**:
If `p : Fin m → Nat` has `∑ p_i = B` and threshold `t > 0` satisfies:
- `∀ i, exp (d i) / 4 ^ (p i) ≤ t ^ 2`
- `∀ i, 0 < p i → t ^ 2 / 4 ≤ exp (d i) / 4 ^ (p i)`
then `∑ i, exp (d i) / 4 ^ (p i) ≤ ∑ i, psiG t (d i) - (3 / 4) * t ^ 2 * B`. -/
theorem greedyP_lagrangian_le {m B : Nat} (d : Fin m → ℝ) (p : Fin m → Nat) {t : ℝ}
    (ht : 0 < t) (hsum : (∑ i : Fin m, p i) = B)
    (hub : ∀ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i) ≤ t ^ 2)
    (hlb : ∀ i : Fin m, 0 < p i → t ^ 2 / 4 ≤ Real.exp (d i) / (4 : ℝ) ^ (p i)) :
    (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i)) ≤
      (∑ i : Fin m, psiG t (d i)) - (3 / 4 : ℝ) * t ^ 2 * (B : ℝ) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht
  have hcoord : ∀ i : Fin m,
      Real.exp (d i) / (4 : ℝ) ^ (p i) + (3 / 4 : ℝ) * t ^ 2 * (p i : ℝ) ≤ psiG t (d i) := by
    intro i
    by_cases hp : p i = 0
    · rw [hp]; simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, add_zero]
      have h1 : Real.exp (d i) ≤ t ^ 2 := by simpa [hp] using hub i
      have hd : d i ≤ 2 * Real.log t := by
        have := Real.log_le_log (Real.exp_pos (d i)) h1
        rw [Real.log_exp, Real.log_pow] at this
        push_cast at this
        linarith
      unfold psiG
      rw [if_pos hd]
    · have hp_pos : 0 < p i := Nat.pos_of_ne_zero hp
      have hhi := hub i
      have hlo := hlb i hp_pos
      -- Since p i ≥ 1 and exp(d i) / 4^(p i) ≥ t^2 / 4, exp(d i) ≥ t^2 * 4^(p i - 1) ≥ t^2, so d i ≥ 2 ln t!
      have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ (p i - 1) := one_le_pow₀ (by norm_num)
      have h4_eq : (4 : ℝ) ^ (p i) = 4 * (4 : ℝ) ^ (p i - 1) := by
        cases hpi : p i with
        | zero => omega
        | succ k => simp [pow_succ]; ring
      have hexp_ge : t ^ 2 ≤ Real.exp (d i) := by
        have h4p_pos : (0 : ℝ) < (4 : ℝ) ^ (p i) := by positivity
        have h1 : t ^ 2 / 4 * (4 : ℝ) ^ (p i) ≤ Real.exp (d i) := (le_div_iff₀ h4p_pos).mp hlo
        rw [h4_eq] at h1
        nlinarith
      have hd_ge : 2 * Real.log t ≤ d i := by
        have := Real.log_le_log ht2_pos hexp_ge
        rw [Real.log_exp, Real.log_pow] at this
        push_cast at this
        linarith
      have hpsi : psiG t (d i) = t ^ 2 * (1 + (3 / 4 : ℝ) * (d i - 2 * Real.log t) / (2 * Real.log 2)) := by
        unfold psiG
        by_cases hlt : d i ≤ 2 * Real.log t
        · have heq : d i = 2 * Real.log t := le_antisymm hlt hd_ge
          rw [if_pos hlt, heq]
          have : Real.exp (2 * Real.log t) = t ^ 2 := by
            rw [show 2 * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; ring,
              Real.exp_log ht2_pos]
          rw [this]; ring
        · rw [if_neg hlt]
      rw [hpsi]
      set u : ℝ := (d i - 2 * Real.log t) / (2 * Real.log 2) - ((p i : ℝ) - 1)
      have hu0 : 0 ≤ u := by
        have h1 : t ^ 2 * (4 : ℝ) ^ (p i - 1) ≤ Real.exp (d i) := by
          have h4p_pos : (0 : ℝ) < (4 : ℝ) ^ (p i) := by positivity
          have := (le_div_iff₀ h4p_pos).mp hlo
          rw [h4_eq] at this; linarith
        have hlog := Real.log_le_log (by positivity) h1
        rw [Real.log_exp, Real.log_mul (ne_of_gt ht2_pos) (by positivity), Real.log_pow, Real.log_pow] at hlog
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
        rw [hlog4] at hlog
        have hcast : ((p i - 1 : Nat) : ℝ) = (p i : ℝ) - 1 := Nat.cast_sub hp_pos
        rw [hcast] at hlog
        push_cast at hlog
        simp only [u]
        rw [sub_nonneg, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]
        linarith
      have hu1 : u ≤ 1 := by
        have h1 : Real.exp (d i) ≤ t ^ 2 * (4 : ℝ) ^ (p i) :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (p i))).mp hhi
        have hlog := Real.log_le_log (Real.exp_pos (d i)) h1
        rw [Real.log_exp, Real.log_mul (ne_of_gt ht2_pos) (by positivity), Real.log_pow, Real.log_pow] at hlog
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
        rw [hlog4] at hlog
        push_cast at hlog
        simp only [u]
        have h2 : (d i - 2 * Real.log t) / (2 * Real.log 2) ≤ (p i : ℝ) := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]
          linarith
        linarith
      have hval : Real.exp (d i) / (4 : ℝ) ^ (p i) = t ^ 2 * (4 : ℝ) ^ (u - 1) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
        have ht2_eq : t ^ 2 = Real.exp (2 * Real.log t) := by
          rw [show 2 * Real.log t = Real.log (t ^ 2) by rw [Real.log_pow]; ring,
            Real.exp_log ht2_pos]
        have h4p_eq : (4 : ℝ) ^ (p i) = Real.exp ((p i : ℝ) * (2 * Real.log 2)) := by
          have hlog4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), hlog4, mul_comm]
        rw [h4p_eq, ← Real.exp_sub, ht2_eq, ← Real.exp_add]
        congr 1
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
        rw [hlog4]
        simp only [u]
        field_simp
        ring
      have hp_eq : (p i : ℝ) = (d i - 2 * Real.log t) / (2 * Real.log 2) + (1 - u) := by
        simp only [u]; ring
      rw [hval, hp_eq]
      have hch := four_rpow_chord_le_one hu0 hu1
      have hmul := mul_le_mul_of_nonneg_left hch (le_of_lt ht2_pos)
      have hlhs_eq : t ^ 2 * (4 : ℝ) ^ (u - 1) + (3 / 4 : ℝ) * t ^ 2 * ((d i - 2 * Real.log t) / (2 * Real.log 2) + (1 - u)) =
          t ^ 2 * ((4 : ℝ) ^ (u - 1) + (3 / 4 : ℝ) * (1 - u)) + t ^ 2 * ((3 / 4 : ℝ) * (d i - 2 * Real.log t) / (2 * Real.log 2)) := by ring
      have hrhs_eq : t ^ 2 * (1 + (3 / 4 : ℝ) * (d i - 2 * Real.log t) / (2 * Real.log 2)) =
          t ^ 2 * 1 + t ^ 2 * ((3 / 4 : ℝ) * (d i - 2 * Real.log t) / (2 * Real.log 2)) := by ring
      linarith
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  have hB : (∑ i : Fin m, (p i : ℝ)) = (B : ℝ) := by exact_mod_cast hsum
  rw [hB] at hsum_le
  linarith

/-- **Exact Greedy `e`-Allocation `ψ_H` Bound (ZERO `+1` rounding loss!)**:
If `e : Fin m → Nat` has `∑ e_i = E` and threshold `s > 0` satisfies:
- `∀ i, s ^ 2 / 4 ≤ (4 : ℝ) ^ (e i) * exp (d i)`
- `∀ i, 0 < e i → (4 : ℝ) ^ (e i) * exp (d i) ≤ s ^ 2`
then `∑ i, (if 0 < e i then (4 : ℝ) ^ (e i) * exp (d i) else 0) ≤ ∑ i, psiH s (d i) + (3 / 4) * s ^ 2 * E`. -/
theorem greedyE_lagrangian_le {m E : Nat} (d : Fin m → ℝ) (e : Fin m → Nat) {s : ℝ}
    (hs : 0 < s) (hsum : (∑ i : Fin m, e i) = E)
    (hlb : ∀ i : Fin m, s ^ 2 / 4 ≤ (4 : ℝ) ^ (e i) * Real.exp (d i))
    (hub : ∀ i : Fin m, 0 < e i → (4 : ℝ) ^ (e i) * Real.exp (d i) ≤ s ^ 2) :
    (∑ i : Fin m, if 0 < e i then (4 : ℝ) ^ (e i) * Real.exp (d i) else 0) ≤
      (∑ i : Fin m, psiH s (d i)) + (3 / 4 : ℝ) * s ^ 2 * (E : ℝ) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs
  have hcoord : ∀ i : Fin m,
      (if 0 < e i then (4 : ℝ) ^ (e i) * Real.exp (d i) else 0) -
        (3 / 4 : ℝ) * s ^ 2 * (e i : ℝ) ≤ psiH s (d i) := by
    intro i
    by_cases he : e i = 0
    · rw [he]; simp only [lt_self_iff_false, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero]
      have h1 : s ^ 2 / 4 ≤ Real.exp (d i) := by simpa [he] using hlb i
      have hd : 2 * Real.log s - 2 * Real.log 2 ≤ d i := by
        have hlog := Real.log_le_log (by positivity : (0 : ℝ) < s ^ 2 / 4) h1
        rw [Real.log_exp, Real.log_div (ne_of_gt hs2_pos) (by norm_num), Real.log_pow,
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog
        push_cast at hlog
        linarith
      unfold psiH
      by_cases hle : d i ≤ 2 * Real.log s - 2 * Real.log 2
      · have heq : d i = 2 * Real.log s - 2 * Real.log 2 := le_antisymm hle hd
        rw [if_pos hle, heq]
        have : (2 * Real.log s - (2 * Real.log s - 2 * Real.log 2)) / (2 * Real.log 2) = 1 := by
          field_simp; ring
        have hsimp : (3 / 4 : ℝ) * (2 * Real.log s - (2 * Real.log s - 2 * Real.log 2)) / (2 * Real.log 2) = 3 / 4 := by
          field_simp; ring
        rw [hsimp]; nlinarith
      · rw [if_neg hle]
    · have he_pos : 0 < e i := Nat.pos_of_ne_zero he
      simp only [he_pos, ↓reduceIte]
      have hhi := hub i he_pos
      have hlo := hlb i
      have h4_ge4 : (4 : ℝ) ≤ (4 : ℝ) ^ (e i) := by
        calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
          _ ≤ (4 : ℝ) ^ (e i) := pow_le_pow_right₀ (by norm_num) he_pos
      have hexp_le : Real.exp (d i) ≤ s ^ 2 / 4 := by nlinarith [Real.exp_pos (d i)]
      have hd_le : d i ≤ 2 * Real.log s - 2 * Real.log 2 := by
        have hlog := Real.log_le_log (Real.exp_pos (d i)) hexp_le
        rw [Real.log_exp, Real.log_div (ne_of_gt hs2_pos) (by norm_num), Real.log_pow,
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog
        push_cast at hlog
        linarith
      unfold psiH
      rw [if_pos hd_le]
      set u : ℝ := 1 - ((2 * Real.log s - d i) / (2 * Real.log 2) - (e i : ℝ))
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
      have hu0 : 0 ≤ u := by
        have hlog := Real.log_le_log (by positivity : (0 : ℝ) < s ^ 2 / 4) hlo
        rw [Real.log_div (ne_of_gt hs2_pos) (by norm_num), Real.log_pow, hlog4,
          Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos (d i))), Real.log_pow, hlog4,
          Real.log_exp] at hlog
        push_cast at hlog
        simp only [u]
        have h1 : (2 * Real.log s - d i) / (2 * Real.log 2) ≤ (e i : ℝ) + 1 := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]; linarith
        linarith
      have hu1 : u ≤ 1 := by
        have hlog := Real.log_le_log (by positivity) hhi
        rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos (d i))), Real.log_pow, hlog4,
          Real.log_exp, Real.log_pow] at hlog
        push_cast at hlog
        simp only [u]
        have h1 : (e i : ℝ) ≤ (2 * Real.log s - d i) / (2 * Real.log 2) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]; linarith
        linarith
      have hval : (4 : ℝ) ^ (e i) * Real.exp (d i) = s ^ 2 * (4 : ℝ) ^ (u - 1) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), hlog4]
        have hs2_eq : s ^ 2 = Real.exp (2 * Real.log s) := by
          rw [show 2 * Real.log s = Real.log (s ^ 2) by rw [Real.log_pow]; ring,
            Real.exp_log hs2_pos]
        have h4e_eq : (4 : ℝ) ^ (e i) = Real.exp ((e i : ℝ) * (2 * Real.log 2)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), hlog4, mul_comm]
        rw [h4e_eq, ← Real.exp_add, hs2_eq, ← Real.exp_add]
        congr 1
        simp only [u]
        field_simp
        ring
      have he_eq : (e i : ℝ) = (2 * Real.log s - d i) / (2 * Real.log 2) - (1 - u) := by
        simp only [u]; ring
      rw [hval, he_eq]
      have hch := four_rpow_chord_le_one hu0 hu1
      have hmul := mul_le_mul_of_nonneg_left hch (le_of_lt hs2_pos)
      have hlhs_eq : s ^ 2 * (4 : ℝ) ^ (u - 1) - (3 / 4 : ℝ) * s ^ 2 * ((2 * Real.log s - d i) / (2 * Real.log 2) - (1 - u)) =
          s ^ 2 * ((4 : ℝ) ^ (u - 1) + (3 / 4 : ℝ) * (1 - u)) - s ^ 2 * ((3 / 4 : ℝ) * (2 * Real.log s - d i) / (2 * Real.log 2)) := by ring
      have hrhs_eq : s ^ 2 * (1 - (3 / 4 : ℝ) * (2 * Real.log s - d i) / (2 * Real.log 2)) =
          s ^ 2 * 1 - s ^ 2 * ((3 / 4 : ℝ) * (2 * Real.log s - d i) / (2 * Real.log 2)) := by ring
      linarith
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
  have hE : (∑ i : Fin m, (e i : ℝ)) = (E : ℝ) := by exact_mod_cast hsum
  rw [hE] at hsum_le
  linarith

/-! ## Section 3: Pure-Integer `O(m + |terms|)` Difference-Array Farkas Dual Verifier -/

/-- Compact representation of the 7 linear constraint families in Wave-4's polytope.
Every RHS is scaled by a common positive constant `scale : ℝ` (e.g. `10^6` or `2^20`),
so all certificate verification runs in exact `Int` arithmetic! -/
inductive W4Constraint where
  | lllStep (j : Nat) (rhs : Int)        -- `d j - d (j+1) ≤ rhs / scale`
  | prefixLB (r : Nat)                    -- `-∑_{j < r} d j ≤ 0`
  | prefixLBSlack (r : Nat) (rhs : Int)   -- `-∑_{j < r} d j ≤ rhs / scale`
  | prefixUB (r : Nat) (rhs : Int)        -- `∑_{j < r} d j ≤ rhs / scale`
  | primalBlk (i L : Nat) (rhs : Int)     -- `L * d i - ∑_{u=i}^{i+L-1} d u ≤ rhs / scale`
  | dualBlk (j L : Nat) (rhs : Int)       -- `∑_{u=j+1-L}^{j} d u - L * d j ≤ rhs / scale`
  | stepIBound (i s : Nat) (rhs : Int)    -- `s * d i + ∑_{j < i} d j ≤ rhs / scale`
  | d0Lower (rhs : Int)                   -- `-d 0 ≤ -rhs / scale`
  deriving Repr, DecidableEq

/-- Range sum `∑_{u = a}^{b - 1} d u` safely clipped to `Fin m`. -/
def rangeSum {m : Nat} (d : Fin m → ℝ) (a b : Nat) : ℝ :=
  ∑ i : Fin m, if a ≤ i.val ∧ i.val < b then d i else 0

/-- Point evaluation `d idx` (0 if out of range). -/
def ptVal {m : Nat} (d : Fin m → ℝ) (idx : Nat) : ℝ :=
  if h : idx < m then d ⟨idx, h⟩ else 0

def W4Constraint.lhs {m : Nat} (d : Fin m → ℝ) : W4Constraint → ℝ
  | .lllStep j _      => ptVal d j - ptVal d (j + 1)
  | .prefixLB r       => -rangeSum d 0 r
  | .prefixLBSlack r _ => -rangeSum d 0 r
  | .prefixUB r _     => rangeSum d 0 r
  | .primalBlk i L _  => (L : ℝ) * ptVal d i - rangeSum d i (i + L)
  | .dualBlk j L _    => rangeSum d (j + 1 - L) (j + 1) - (L : ℝ) * ptVal d j
  | .stepIBound i s _ => (s : ℝ) * ptVal d i + rangeSum d 0 i
  | .d0Lower _        => -ptVal d 0

def W4Constraint.rhsInt : W4Constraint → Int
  | .lllStep _ r      => r
  | .prefixLB _       => 0
  | .prefixLBSlack _ r => r
  | .prefixUB _ r     => r
  | .primalBlk _ _ r  => r
  | .dualBlk _ _ r    => r
  | .stepIBound _ _ r => r
  | .d0Lower r        => -r

def W4Constraint.satisfied {m : Nat} (scale : ℝ) (d : Fin m → ℝ) (c : W4Constraint) : Prop :=
  c.lhs d ≤ (c.rhsInt : ℝ) / scale

/-- Point-and-range accumulator: `(pt, diff)` represents weight vector
`w_eff(i) = pt[i] + ∑_{j ≤ i} diff[j]`. -/
def addAt (arr : Array Int) (idx : Nat) (v : Int) : Array Int :=
  if h : idx < arr.size then arr.set idx (arr[idx] + v) h else arr

def addRange (diff : Array Int) (a b : Nat) (v : Int) : Array Int :=
  if a < b then
    addAt (addAt diff a v) b (-v)
  else
    diff

def accumConstraint (m : Nat) (pt diff : Array Int) (c : W4Constraint) (y : Int) :
    Array Int × Array Int :=
  match c with
  | .lllStep j _ =>
      (addAt (addAt pt j y) (j + 1) (-y), diff)
  | .prefixLB r =>
      (pt, addRange diff 0 (min r m) (-y))
  | .prefixLBSlack r _ =>
      (pt, addRange diff 0 (min r m) (-y))
  | .prefixUB r _ =>
      (pt, addRange diff 0 (min r m) y)
  | .primalBlk i L _ =>
      (addAt pt i (y * (L : Int)), addRange diff (min i m) (min (i + L) m) (-y))
  | .dualBlk j L _ =>
      (addAt pt j (-(y * (L : Int))), addRange diff (min (j + 1 - L) m) (min (j + 1) m) y)
  | .stepIBound i s _ =>
      (addAt pt i (y * (s : Int)), addRange diff 0 (min i m) y)
  | .d0Lower _ =>
      (addAt pt 0 (-y), diff)

def accumTerms (m : Nat) (cs : Array W4Constraint) :
    List (Nat × Nat) → Array Int → Array Int → Int → Option (Array Int × Array Int × Int)
  | [], pt, diff, rhsAcc => some (pt, diff, rhsAcc)
  | (idx, mult) :: rest, pt, diff, rhsAcc =>
      if h : idx < cs.size then
        let c := cs[idx]
        let y : Int := (mult : Int)
        let (pt', diff') := accumConstraint m pt diff c y
        accumTerms m cs rest pt' diff' (rhsAcc + y * c.rhsInt)
      else
        none

def checkWeightsLoop (m : Nat) (pt diff w : Array Int) (lamEq : Int) :
    Nat → Int → Bool
  | 0, _ => true
  | rem + 1, pref =>
      let i := m - (rem + 1)
      let pref' := pref + diff.getD i 0
      if pt.getD i 0 + pref' + lamEq == w.getD i 0 then
        checkWeightsLoop m pt diff w lamEq rem pref'
      else
        false

/-- **Fast `O(m + |terms|)` kernel Farkas dual verifier**:
verifies `∑_{i < m} w[i] * d_i ≤ rhsBound / scale` under `∑ d_i = 0` and `∀ c ∈ cs, c.satisfied`.
Note: `w` entries are integers scaled by `wScale`? Here `w[i]` is exact `Int` (so `y` and `lamEq`
scale the constraint side identically: `∑ y_c * c.lhs d + lamEq * ∑ d_i = ∑ w[i] * d_i`). -/
def checkFarkasLinear (m : Nat) (cs : Array W4Constraint) (w : Array Int)
    (rhsBound lamEq : Int) (terms : List (Nat × Nat)) : Bool :=
  if w.size != m then false
  else
    let pt0 := Array.replicate m (0 : Int)
    let diff0 := Array.replicate (m + 1) (0 : Int)
    match accumTerms m cs terms pt0 diff0 0 with
    | none => false
    | some (pt, diff, rhsAcc) =>
        decide (rhsAcc ≤ rhsBound) && checkWeightsLoop m pt diff w lamEq m 0

/-! ### Exact Soundness Proof via Discrete Abel Summation -/

private def evalPtDiff {m : Nat} (d : Fin m → ℝ) (pt diff : Array Int) : ℝ :=
  (∑ i : Fin m, (pt.getD i.val 0 : ℝ) * d i) +
  (∑ j : Fin m, (diff.getD j.val 0 : ℝ) * rangeSum d j.val m)

private theorem getD_addAt_eq (arr : Array Int) (idx i : Nat) (v : Int) (hidx : idx < arr.size) :
    (addAt arr idx v).getD i 0 = arr.getD i 0 + if i = idx then v else 0 := by
  unfold addAt
  rw [dif_pos hidx]
  simp only [Array.getD, Array.size_set]
  by_cases hi : i < arr.size
  · rw [dif_pos hi, dif_pos hi]
    by_cases heq : i = idx
    · subst heq; simp [Array.getElem_set_self]
    · simp [Array.getElem_set, heq, Ne.symm heq]
  · rw [dif_neg hi, dif_neg hi]
    have hne : i ≠ idx := by omega
    simp [hne]

private theorem addAt_size (arr : Array Int) (idx : Nat) (v : Int) :
    (addAt arr idx v).size = arr.size := by
  unfold addAt; split_ifs <;> simp

private theorem addRange_size (diff : Array Int) (a b : Nat) (v : Int) :
    (addRange diff a b v).size = diff.size := by
  unfold addRange; split_ifs <;> simp [addAt_size]

private theorem evalPtDiff_addAt_pt {m : Nat} (d : Fin m → ℝ) (pt diff : Array Int)
    (hpt : pt.size = m) (idx : Nat) (v : Int) :
    evalPtDiff d (addAt pt idx v) diff = evalPtDiff d pt diff + (v : ℝ) * ptVal d idx := by
  unfold evalPtDiff ptVal
  by_cases hidx : idx < m
  · have hidx' : idx < pt.size := by omega
    have hsum : (∑ i : Fin m, ((addAt pt idx v).getD i.val 0 : ℝ) * d i) =
        (∑ i : Fin m, (pt.getD i.val 0 : ℝ) * d i) + (v : ℝ) * d ⟨idx, hidx⟩ := by
      have hrew : ∀ i : Fin m, ((addAt pt idx v).getD i.val 0 : ℝ) * d i =
          (pt.getD i.val 0 : ℝ) * d i + if i = ⟨idx, hidx⟩ then (v : ℝ) * d i else 0 := by
        intro i
        rw [getD_addAt_eq pt idx i.val v hidx']
        by_cases heq : i = ⟨idx, hidx⟩
        · subst heq; simp; ring
        · have hval : i.val ≠ idx := fun h => heq (Fin.ext h)
          simp [heq, hval]
      simp_rw [hrew]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    rw [dif_pos hidx, hsum]; ring
  · have hnot : ¬ (idx < pt.size) := by omega
    unfold addAt; rw [dif_neg hnot, dif_neg hidx]; ring

private theorem evalPtDiff_addAt_diff {m : Nat} (d : Fin m → ℝ) (pt diff : Array Int)
    (hdiff : diff.size = m + 1) (idx : Nat) (hidx : idx ≤ m) (v : Int) :
    evalPtDiff d pt (addAt diff idx v) = evalPtDiff d pt diff + (v : ℝ) * rangeSum d idx m := by
  unfold evalPtDiff
  have hidx' : idx < diff.size := by omega
  by_cases hlt : idx < m
  · have hsum : (∑ j : Fin m, ((addAt diff idx v).getD j.val 0 : ℝ) * rangeSum d j.val m) =
        (∑ j : Fin m, (diff.getD j.val 0 : ℝ) * rangeSum d j.val m) + (v : ℝ) * rangeSum d idx m := by
      have hrew : ∀ j : Fin m, ((addAt diff idx v).getD j.val 0 : ℝ) * rangeSum d j.val m =
          (diff.getD j.val 0 : ℝ) * rangeSum d j.val m +
            if j = ⟨idx, hlt⟩ then (v : ℝ) * rangeSum d j.val m else 0 := by
        intro j
        rw [getD_addAt_eq diff idx j.val v hidx']
        by_cases heq : j = ⟨idx, hlt⟩
        · subst heq; simp; ring
        · have hval : j.val ≠ idx := fun h => heq (Fin.ext h)
          simp [heq, hval]
      simp_rw [hrew]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    rw [hsum]; ring
  · have heq_m : idx = m := by omega
    rw [heq_m]
    have hzero : rangeSum d m m = 0 := by
      unfold rangeSum; apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]
    have hsame : (∑ j : Fin m, ((addAt diff m v).getD j.val 0 : ℝ) * rangeSum d j.val m) =
        (∑ j : Fin m, (diff.getD j.val 0 : ℝ) * rangeSum d j.val m) := by
      apply Finset.sum_congr rfl; intro j _
      rw [getD_addAt_eq diff m j.val v (by omega)]
      have hne : j.val ≠ m := ne_of_lt j.isLt
      simp [hne]
    rw [hsame, hzero]; ring

private theorem rangeSum_sub_eq {m : Nat} (d : Fin m → ℝ) {a b : Nat} (hab : a ≤ b) (hb : b ≤ m) :
    rangeSum d a m - rangeSum d b m = rangeSum d a b := by
  unfold rangeSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  by_cases ha : a ≤ i.val <;> by_cases hbi : i.val < b
  · have hnb : ¬ (b ≤ i.val) := by omega
    simp [ha, hbi, hnb, hi]
  · have hge : b ≤ i.val := by omega
    simp [ha, hbi, hge, hi]
  · have hnb : ¬ (b ≤ i.val) := by omega
    simp [ha, hbi, hnb, hi]
  · omega

private theorem rangeSum_min_eq {m : Nat} (d : Fin m → ℝ) (a b : Nat) :
    rangeSum d (min a m) (min b m) = rangeSum d a b := by
  unfold rangeSum
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  by_cases h1 : a ≤ i.val ∧ i.val < b
  · have h2 : min a m ≤ i.val ∧ i.val < min b m := by omega
    simp [h1, h2]
  · have h2 : ¬ (min a m ≤ i.val ∧ i.val < min b m) := by omega
    simp only [h1, h2, ↓reduceIte]

private theorem evalPtDiff_addRange {m : Nat} (d : Fin m → ℝ) (pt diff : Array Int)
    (hdiff : diff.size = m + 1) (a b : Nat) (ha : a ≤ m) (hb : b ≤ m) (v : Int) :
    evalPtDiff d pt (addRange diff a b v) = evalPtDiff d pt diff + (v : ℝ) * rangeSum d a b := by
  unfold addRange
  split_ifs with hab
  · have hs1 : (addAt diff a v).size = m + 1 := by rw [addAt_size, hdiff]
    rw [evalPtDiff_addAt_diff d pt (addAt diff a v) hs1 b hb (-v),
      evalPtDiff_addAt_diff d pt diff hdiff a ha v]
    have hsub := rangeSum_sub_eq d (le_of_lt hab) hb
    push_cast
    rw [← hsub]; ring
  · have hzero : rangeSum d a b = 0 := by
      unfold rangeSum; apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]
    rw [hzero]; ring

private theorem accumConstraint_sizes {m : Nat} (pt diff : Array Int) (c : W4Constraint) (y : Int)
    (hpt : pt.size = m) (hdiff : diff.size = m + 1) :
    (accumConstraint m pt diff c y).1.size = m ∧ (accumConstraint m pt diff c y).2.size = m + 1 := by
  cases c <;> simp [accumConstraint, addAt_size, addRange_size, hpt, hdiff]

private theorem evalPtDiff_accumConstraint {m : Nat} (d : Fin m → ℝ) (pt diff : Array Int)
    (hpt : pt.size = m) (hdiff : diff.size = m + 1) (c : W4Constraint) (y : Int) :
    let res := accumConstraint m pt diff c y
    evalPtDiff d res.1 res.2 = evalPtDiff d pt diff + (y : ℝ) * c.lhs d := by
  cases c with
  | lllStep j rhs =>
    simp only [accumConstraint, W4Constraint.lhs]
    have hs1 : (addAt pt j y).size = m := by rw [addAt_size, hpt]
    rw [evalPtDiff_addAt_pt d (addAt pt j y) diff hs1 (j + 1) (-y),
      evalPtDiff_addAt_pt d pt diff hpt j y]
    push_cast; ring
  | prefixLB r =>
    simp only [accumConstraint, W4Constraint.lhs]
    have hrm : rangeSum d 0 (min r m) = rangeSum d 0 r := by
      have h0 : (0 : Nat) = min 0 m := (Nat.min_eq_left (Nat.zero_le _)).symm
      conv_lhs => rw [h0]
      exact rangeSum_min_eq d 0 r
    rw [evalPtDiff_addRange d pt diff hdiff 0 (min r m) (Nat.zero_le _) (min_le_right _ _) (-y), hrm]
    push_cast; ring
  | prefixLBSlack r rhs =>
    simp only [accumConstraint, W4Constraint.lhs]
    have hrm : rangeSum d 0 (min r m) = rangeSum d 0 r := by
      have h0 : (0 : Nat) = min 0 m := (Nat.min_eq_left (Nat.zero_le _)).symm
      conv_lhs => rw [h0]
      exact rangeSum_min_eq d 0 r
    rw [evalPtDiff_addRange d pt diff hdiff 0 (min r m) (Nat.zero_le _) (min_le_right _ _) (-y), hrm]
    push_cast; ring
  | prefixUB r rhs =>
    simp only [accumConstraint, W4Constraint.lhs]
    have hrm : rangeSum d 0 (min r m) = rangeSum d 0 r := by
      have h0 : (0 : Nat) = min 0 m := (Nat.min_eq_left (Nat.zero_le _)).symm
      conv_lhs => rw [h0]
      exact rangeSum_min_eq d 0 r
    rw [evalPtDiff_addRange d pt diff hdiff 0 (min r m) (Nat.zero_le _) (min_le_right _ _) y, hrm]
  | primalBlk i L rhs =>
    simp only [accumConstraint, W4Constraint.lhs]
    have hs1 : (addAt pt i (y * (L : Int))).size = m := by rw [addAt_size, hpt]
    rw [evalPtDiff_addRange d (addAt pt i (y * (L : Int))) diff hdiff (min i m) (min (i + L) m)
        (min_le_right _ _) (min_le_right _ _) (-y),
      evalPtDiff_addAt_pt d pt diff hpt i (y * (L : Int)), rangeSum_min_eq]
    push_cast; ring
  | dualBlk j L rhs =>
    simp only [accumConstraint, W4Constraint.lhs]
    have hs1 : (addAt pt j (-(y * (L : Int)))).size = m := by rw [addAt_size, hpt]
    rw [evalPtDiff_addRange d (addAt pt j (-(y * (L : Int)))) diff hdiff (min (j + 1 - L) m) (min (j + 1) m)
        (min_le_right _ _) (min_le_right _ _) y,
      evalPtDiff_addAt_pt d pt diff hpt j (-(y * (L : Int))), rangeSum_min_eq]
    push_cast; ring
  | stepIBound i s rhs =>
    simp only [accumConstraint, W4Constraint.lhs]
    have hs1 : (addAt pt i (y * (s : Int))).size = m := by rw [addAt_size, hpt]
    have him : rangeSum d 0 (min i m) = rangeSum d 0 i := by
      have h0 : (0 : Nat) = min 0 m := (Nat.min_eq_left (Nat.zero_le _)).symm
      conv_lhs => rw [h0]
      exact rangeSum_min_eq d 0 i
    rw [evalPtDiff_addRange d (addAt pt i (y * (s : Int))) diff hdiff 0 (min i m)
        (Nat.zero_le _) (min_le_right _ _) y,
      evalPtDiff_addAt_pt d pt diff hpt i (y * (s : Int)), him]
    push_cast; ring
  | d0Lower rhs =>
    simp only [accumConstraint, W4Constraint.lhs]
    rw [evalPtDiff_addAt_pt d pt diff hpt 0 (-y)]
    push_cast; ring

/-- **Discrete Abel Summation**:
`∑_{j < m} diff[j] * (∑_{i = j}^{m - 1} d i) = ∑_{i < m} (∑_{j ≤ i} diff[j]) * d i`. -/
private theorem abel_sum_diff {m : Nat} (d : Fin m → ℝ) (diff : Array Int) :
    (∑ j : Fin m, (diff.getD j.val 0 : ℝ) * rangeSum d j.val m) =
      ∑ i : Fin m, (∑ j : Fin m, if j.val ≤ i.val then (diff.getD j.val 0 : ℝ) else 0) * d i := by
  have hlhs : (∑ j : Fin m, (diff.getD j.val 0 : ℝ) * rangeSum d j.val m) =
      ∑ j : Fin m, ∑ i : Fin m, if j.val ≤ i.val then (diff.getD j.val 0 : ℝ) * d i else 0 := by
    apply Finset.sum_congr rfl; intro j _
    unfold rangeSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have hi := i.isLt
    by_cases h : j.val ≤ i.val
    · simp [h, hi]
    · simp [h]
  rw [hlhs, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  split_ifs <;> ring

private def prefSumArr (diff : Array Int) (k : Nat) : Int :=
  ∑ j ∈ Finset.range k, diff.getD j 0

private theorem prefSumArr_succ (diff : Array Int) (k : Nat) :
    prefSumArr diff (k + 1) = prefSumArr diff k + diff.getD k 0 := by
  unfold prefSumArr
  rw [Finset.sum_range_succ]

private theorem prefSumArr_eq_fin_sum {m : Nat} (diff : Array Int) (i : Fin m) :
    (prefSumArr diff (i.val + 1) : ℝ) =
      ∑ j : Fin m, if j.val ≤ i.val then (diff.getD j.val 0 : ℝ) else 0 := by
  unfold prefSumArr
  push_cast
  have h1 : (∑ j : Fin m, if j.val ≤ i.val then (diff.getD j.val 0 : ℝ) else 0) =
      ∑ j ∈ Finset.range m, if j ≤ i.val then (diff.getD j 0 : ℝ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then (diff.getD j 0 : ℝ) else 0)]
  rw [h1, ← Finset.sum_filter]
  have hfilt : (Finset.range m).filter (fun j => j ≤ i.val) = Finset.range (i.val + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := i.isLt; omega
  rw [hfilt]

private theorem checkWeightsLoop_spec {m : Nat} (pt diff w : Array Int) (lamEq : Int) :
    ∀ (rem : Nat) (hrem : rem ≤ m),
      checkWeightsLoop m pt diff w lamEq rem (prefSumArr diff (m - rem)) = true →
      ∀ (i : Fin m), m - rem ≤ i.val →
        pt.getD i.val 0 + prefSumArr diff (i.val + 1) + lamEq = w.getD i.val 0 := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ i hi; have := i.isLt; omega
  | succ r ih =>
    intro hrem hchk i hi
    unfold checkWeightsLoop at hchk
    dsimp only at hchk
    have hidx : m - (r + 1) < m := by omega
    have hpref : prefSumArr diff (m - (r + 1)) + diff.getD (m - (r + 1)) 0 =
        prefSumArr diff (m - (r + 1) + 1) := (prefSumArr_succ diff (m - (r + 1))).symm
    have hstep : m - (r + 1) + 1 = m - r := by omega
    rw [hpref] at hchk
    split_ifs at hchk with heq
    · rcases Nat.eq_or_lt_of_le hi with hcur | hgt
      · rw [← hcur]; exact of_decide_eq_true (by simpa using heq)
      · rw [hstep] at hchk
        exact ih (by omega) hchk i (by omega)

private theorem accumTerms_sound {m : Nat} (scale : ℝ) (hscale : 0 < scale)
    (d : Fin m → ℝ) (cs : Array W4Constraint)
    (hsat : ∀ k (hk : k < cs.size), (cs[k]).satisfied scale d) :
    ∀ (terms : List (Nat × Nat)) (pt diff : Array Int) (rhsAcc : Int)
      (pt' diff' : Array Int) (rhsAcc' : Int),
      pt.size = m → diff.size = m + 1 →
      evalPtDiff d pt diff ≤ (rhsAcc : ℝ) / scale →
      accumTerms m cs terms pt diff rhsAcc = some (pt', diff', rhsAcc') →
      evalPtDiff d pt' diff' ≤ (rhsAcc' : ℝ) / scale := by
  intro terms
  induction terms with
  | nil =>
    intro pt diff rhsAcc pt' diff' rhsAcc' _ _ hle hsome
    simp only [accumTerms, Option.some.injEq, Prod.mk.injEq] at hsome
    rcases hsome with ⟨rfl, rfl, rfl⟩
    exact hle
  | cons head rest ih =>
    rcases head with ⟨idx, mult⟩
    intro pt diff rhsAcc pt' diff' rhsAcc' hpt hdiff hle hsome
    unfold accumTerms at hsome
    by_cases hidx : idx < cs.size
    · rw [dif_pos hidx] at hsome
      have hc_sat := hsat idx hidx
      unfold W4Constraint.satisfied at hc_sat
      have hmult_nn : (0 : ℝ) ≤ ((mult : Int) : ℝ) := by exact_mod_cast Nat.zero_le mult
      have hstep_eval := evalPtDiff_accumConstraint d pt diff hpt hdiff cs[idx] (mult : Int)
      have hsizes := accumConstraint_sizes pt diff cs[idx] (mult : Int) hpt hdiff
      have hstep_le : evalPtDiff d (accumConstraint m pt diff cs[idx] (mult : Int)).1
          (accumConstraint m pt diff cs[idx] (mult : Int)).2 ≤
          ((rhsAcc + (mult : Int) * (cs[idx]).rhsInt : Int) : ℝ) / scale := by
        rw [hstep_eval]
        have hmul := mul_le_mul_of_nonneg_left hc_sat hmult_nn
        have hrhs_eq : ((rhsAcc + (mult : Int) * (cs[idx]).rhsInt : Int) : ℝ) / scale =
            (rhsAcc : ℝ) / scale + ((mult : Int) : ℝ) * ((cs[idx]).rhsInt : ℝ) / scale := by
          push_cast; ring
        rw [hrhs_eq]
        have hmul' : ((mult : Int) : ℝ) * (cs[idx]).lhs d ≤
            ((mult : Int) : ℝ) * ((cs[idx]).rhsInt : ℝ) / scale := by
          simpa [mul_div_assoc] using hmul
        linarith
      exact ih _ _ _ pt' diff' rhsAcc' hsizes.1 hsizes.2 hstep_le hsome
    · rw [dif_neg hidx] at hsome; simp at hsome

/-- **Master `O(m + |terms|)` Farkas Dual Soundness Theorem**:
If `checkFarkasLinear m cs w rhsBound lamEq terms = true`, `scale > 0`, `∑ i, d i = 0`,
and every constraint in `cs` is satisfied by `d`, then
`∑ i : Fin m, (w.getD i.val 0 : ℝ) * d i ≤ (rhsBound : ℝ) / scale`. -/
theorem checkFarkasLinear_sound {m : Nat} {scale : ℝ} (hscale : 0 < scale)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (cs : Array W4Constraint) (hsat : ∀ k (hk : k < cs.size), (cs[k]).satisfied scale d)
    (w : Array Int) (rhsBound lamEq : Int) (terms : List (Nat × Nat))
    (hchk : checkFarkasLinear m cs w rhsBound lamEq terms = true) :
    (∑ i : Fin m, (w.getD i.val 0 : ℝ) * d i) ≤ (rhsBound : ℝ) / scale := by
  unfold checkFarkasLinear at hchk
  by_cases hw : (w.size != m) = true
  · rw [if_pos hw] at hchk; simp at hchk
  · rw [if_neg hw] at hchk
    dsimp only at hchk
    cases hacc : accumTerms m cs terms (Array.replicate m (0 : Int))
        (Array.replicate (m + 1) (0 : Int)) 0 with
    | none => rw [hacc] at hchk; simp at hchk
    | some triple =>
      rcases triple with ⟨pt, diff, rhsAcc⟩
      rw [hacc] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨hrhs_le, hloop⟩
      have h0_eval : evalPtDiff d (Array.replicate m (0 : Int)) (Array.replicate (m + 1) (0 : Int)) ≤
          ((0 : Int) : ℝ) / scale := by
        unfold evalPtDiff
        have h1 : ∀ i : Fin m, ((Array.replicate m (0 : Int)).getD i.val 0 : ℝ) = 0 := by
          intro i; simp [Array.getD]
        have h2 : ∀ j : Fin m, ((Array.replicate (m + 1) (0 : Int)).getD j.val 0 : ℝ) = 0 := by
          intro j; simp [Array.getD]
        simp only [h1, h2, zero_mul, Finset.sum_const_zero, add_zero, Int.cast_zero, zero_div, le_refl]
      have hle_acc := accumTerms_sound scale hscale d cs hsat terms
        (Array.replicate m 0) (Array.replicate (m + 1) 0) 0 pt diff rhsAcc
        (by simp) (by simp) h0_eval hacc
      have hpref0 : prefSumArr diff (m - m) = 0 := by simp [prefSumArr]
      rw [← hpref0] at hloop
      have hw_eq := checkWeightsLoop_spec pt diff w lamEq m le_rfl hloop
      have heval_eq : evalPtDiff d pt diff = ∑ i : Fin m, (w.getD i.val 0 : ℝ) * d i := by
        unfold evalPtDiff
        rw [abel_sum_diff d diff, ← Finset.sum_add_distrib]
        have hlam0 : (∑ i : Fin m, (lamEq : ℝ) * d i) = 0 := by
          rw [← Finset.mul_sum, hsum0, mul_zero]
        have htot : (∑ i : Fin m, (w.getD i.val 0 : ℝ) * d i) =
            (∑ i : Fin m, ((pt.getD i.val 0 : ℝ) * d i +
              (∑ j : Fin m, if j.val ≤ i.val then (diff.getD j.val 0 : ℝ) else 0) * d i)) +
            (∑ i : Fin m, (lamEq : ℝ) * d i) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          have hwi := hw_eq i (by omega)
          have hwiR : (w.getD i.val 0 : ℝ) =
              (pt.getD i.val 0 : ℝ) + (prefSumArr diff (i.val + 1) : ℝ) + (lamEq : ℝ) := by
            have := congrArg (fun z : Int => (z : ℝ)) hwi.symm
            simpa using this
          rw [hwiR, prefSumArr_eq_fin_sum diff i]
          ring
        linarith
      rw [heval_eq] at hle_acc
      have hrhs_cast : (rhsAcc : ℝ) / scale ≤ (rhsBound : ℝ) / scale :=
        div_le_div_of_nonneg_right (by exact_mod_cast hrhs_le) (le_of_lt hscale)
      linarith

/-! ## Section 4: Continuous `t`-Grid & `s`-Grid Covering Theorems -/

/-- **Continuous `t`-Grid Covering Theorem for `‖δ‖₂²`**:
Given a finite grid `tGrid : List ℝ` with `tGrid = [t_0, t_1, ..., t_N]` strictly positive,
covering `[tMin, tMax]` (with `t_0 ≤ tMin`, `tMax ≤ t_N`), if:
- `tMin = Δ_L / √m` (so any `t ≤ tMin` immediately satisfies `∑ e^{d_i}/4^{p_i} ≤ m t² ≤ Δ_L²`),
- `∀ i, exp (d i) ≤ tMax ^ 2` (so any greedy threshold `t` with `B > 0` satisfies `t ≤ tMax`),
- for every consecutive grid interval `[t_lo, t_hi]`,
  `∑ i, psiG t_hi (d i) - (3 / 4) * t_lo ^ 2 * B ≤ Δ_L ^ 2`,
then for ANY greedy allocation `p` with `∑ p_i = B` and stopping threshold `t > 0`,
`∑ i, exp (d i) / 4 ^ (p i) ≤ Δ_L ^ 2`! -/
theorem w4_dl_bound_of_tGrid {m B : Nat} (hm : 0 < m) (hB : 0 < B)
    (d : Fin m → ℝ) (p : Fin m → Nat) {t ΔL : ℝ}
    (ht : 0 < t) (hΔL : 0 ≤ ΔL) (hsum : (∑ i : Fin m, p i) = B)
    (hub : ∀ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i) ≤ t ^ 2)
    (hlb : ∀ i : Fin m, 0 < p i → t ^ 2 / 4 ≤ Real.exp (d i) / (4 : ℝ) ^ (p i))
    (tGrid : List ℝ) (hgrid_nonempty : tGrid ≠ [])
    (hgrid_pos : ∀ x ∈ tGrid, 0 < x)
    (hgrid_lo : (tGrid.head hgrid_nonempty) ^ 2 * (m : ℝ) ≤ ΔL ^ 2)
    (hgrid_hi : ∀ i : Fin m, Real.exp (d i) ≤ (tGrid.getLast hgrid_nonempty) ^ 2)
    (hgrid_intervals : ∀ k (hk : k + 1 < tGrid.length),
      (∑ i : Fin m, psiG (tGrid[k + 1]) (d i)) - (3 / 4 : ℝ) * (tGrid[k]) ^ 2 * (B : ℝ) ≤ ΔL ^ 2) :
    (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i)) ≤ ΔL ^ 2 := by
  by_cases hsmall : t ≤ tGrid.head hgrid_nonempty
  · calc (∑ i : Fin m, Real.exp (d i) / (4 : ℝ) ^ (p i))
        ≤ ∑ _i : Fin m, t ^ 2 := Finset.sum_le_sum (fun i _ => hub i)
      _ = (m : ℝ) * t ^ 2 := by simp
      _ ≤ (m : ℝ) * (tGrid.head hgrid_nonempty) ^ 2 := by
          have ht0_pos := hgrid_pos _ (List.head_mem hgrid_nonempty)
          have hsq : t ^ 2 ≤ (tGrid.head hgrid_nonempty) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg m)
      _ ≤ ΔL ^ 2 := by linarith
  · have hgt_head : tGrid.head hgrid_nonempty < t := lt_of_not_ge hsmall
    -- Since ∑ p_i = B > 0, there exists i0 with p i0 ≥ 1; hence t^2 ≤ 4 * exp(d i0) / 4^(p i0) ≤ exp(d i0) ≤ tLast^2!
    have hex_p : ∃ i0 : Fin m, 0 < p i0 := by
      by_contra hall
      push_neg at hall
      have h0 : (∑ i : Fin m, p i) = 0 :=
        Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hall i))
      omega
    rcases hex_p with ⟨i0, hi0⟩
    have ht_le_last : t ≤ tGrid.getLast hgrid_nonempty := by
      have h1 : t ^ 2 ≤ Real.exp (d i0) := by
        have hlo := hlb i0 hi0
        have h4_eq : (4 : ℝ) ^ (p i0) = 4 * (4 : ℝ) ^ (p i0 - 1) := by
          cases hpi : p i0 with
          | zero => omega
          | succ k => simp [pow_succ]; ring
        have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ (p i0 - 1) := one_le_pow₀ (by norm_num)
        have h2 : t ^ 2 / 4 * (4 : ℝ) ^ (p i0) ≤ Real.exp (d i0) :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (p i0))).mp hlo
        rw [h4_eq] at h2
        nlinarith
      have h2 := hgrid_hi i0
      have hlast_pos := hgrid_pos _ (List.getLast_mem hgrid_nonempty)
      nlinarith
    -- Find k such that tGrid[k] ≤ t ≤ tGrid[k+1]
    have hex_k : ∃ k : Nat, ∃ hk : k + 1 < tGrid.length,
        tGrid[k] ≤ t ∧ t ≤ tGrid[k + 1] := by
      -- Walk from the start of the list
      have hwalk : ∀ (L : List ℝ) (hne : L ≠ []),
          L.head hne < t → t ≤ L.getLast hne →
          ∃ k : Nat, ∃ hk : k + 1 < L.length, L[k] ≤ t ∧ t ≤ L[k + 1] := by
        intro L
        induction L with
        | nil => intro hne; exact absurd rfl hne
        | cons x xs ih =>
          intro hne hx hlast
          cases xs with
          | nil =>
            simp only [List.head_cons, List.getLast_singleton] at hx hlast
            linarith
          | cons y ys =>
            by_cases hty : t ≤ y
            · exact ⟨0, by simp, le_of_lt (by simpa using hx), hty⟩
            · have hgt : y < t := lt_of_not_ge hty
              have hlast' : t ≤ (y :: ys).getLast (by simp) := by simpa using hlast
              rcases ih (by simp) hgt hlast' with ⟨k, hk, h1, h2⟩
              exact ⟨k + 1, by simpa using hk, h1, h2⟩
      exact hwalk tGrid hgrid_nonempty hgt_head ht_le_last
    rcases hex_k with ⟨k, hk, hlo_k, hhi_k⟩
    have hlag := greedyP_lagrangian_le d p ht hsum hub hlb
    have hpsi_mono : (∑ i : Fin m, psiG t (d i)) ≤ ∑ i : Fin m, psiG (tGrid[k + 1]) (d i) :=
      Finset.sum_le_sum (fun i _ => psiG_mono_t ht hhi_k (d i))
    have ht_lo_pos : 0 < tGrid[k] := hgrid_pos _ (List.getElem_mem _)
    have hsq_lo : (tGrid[k]) ^ 2 ≤ t ^ 2 := by nlinarith
    have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hint := hgrid_intervals k hk
    nlinarith

/-- **Continuous `s`-Grid Covering Theorem for `‖x₁ - x₂‖₂²`**:
Given a finite grid `sGrid : List ℝ` strictly positive with `s_0^2 * m ≤ Δ_X^2` and
`4^(E/m) ≤ s_last^2` (or `s ≤ s_last` via `s_last^2 ≥ 4 * 4^(E/m)` since `s^2/4 ≤ (∏ 4^{e_i} e^{d_i})^{1/m} = 4^{E/m}`!),
if every consecutive grid interval `[s_lo, s_hi]` satisfies
`∑ i, psiH s (d i) + (3 / 4) * s_hi ^ 2 * E ≤ Δ_X ^ 2` for all `s ∈ [s_lo, s_hi]`,
then for ANY greedy allocation `e` with `∑ e_i = E`, `∑_{e_i > 0} 4^{e_i} e^{d_i} ≤ Δ_X ^ 2`! -/
theorem w4_dx_bound_of_sGrid {m E : Nat} (hm : 0 < m)
    (d : Fin m → ℝ) (hsum0 : (∑ i : Fin m, d i) = 0)
    (e : Fin m → Nat) {s ΔX : ℝ}
    (hs : 0 < s) (hsumE : (∑ i : Fin m, e i) = E)
    (hlb : ∀ i : Fin m, s ^ 2 / 4 ≤ (4 : ℝ) ^ (e i) * Real.exp (d i))
    (hub : ∀ i : Fin m, 0 < e i → (4 : ℝ) ^ (e i) * Real.exp (d i) ≤ s ^ 2)
    (sGrid : List ℝ) (hgrid_nonempty : sGrid ≠ [])
    (hgrid_pos : ∀ x ∈ sGrid, 0 < x)
    (hgrid_lo : (sGrid.head hgrid_nonempty) ^ 2 * (m : ℝ) ≤ ΔX ^ 2)
    (hgrid_hi : (4 : ℝ) ^ (E + m) ≤ ((sGrid.getLast hgrid_nonempty) ^ 2) ^ m)
    (hgrid_intervals : ∀ k (hk : k + 1 < sGrid.length), ∀ s' : ℝ,
      sGrid[k] ≤ s' → s' ≤ sGrid[k + 1] →
      (∑ i : Fin m, psiH s' (d i)) + (3 / 4 : ℝ) * (sGrid[k + 1]) ^ 2 * (E : ℝ) ≤ ΔX ^ 2) :
    (∑ i : Fin m, if 0 < e i then (4 : ℝ) ^ (e i) * Real.exp (d i) else 0) ≤ ΔX ^ 2 := by
  by_cases hsmall : s ≤ sGrid.head hgrid_nonempty
  · calc (∑ i : Fin m, if 0 < e i then (4 : ℝ) ^ (e i) * Real.exp (d i) else 0)
        ≤ ∑ _i : Fin m, s ^ 2 := by
          apply Finset.sum_le_sum; intro i _
          split_ifs with he
          · exact hub i he
          · positivity
      _ = (m : ℝ) * s ^ 2 := by simp
      _ ≤ (m : ℝ) * (sGrid.head hgrid_nonempty) ^ 2 := by
          have hs0_pos := hgrid_pos _ (List.head_mem hgrid_nonempty)
          have hsq : s ^ 2 ≤ (sGrid.head hgrid_nonempty) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg m)
      _ ≤ ΔX ^ 2 := by linarith
  · have hgt_head : sGrid.head hgrid_nonempty < s := lt_of_not_ge hsmall
    -- Product bound: (s^2 / 4)^m ≤ ∏_i (4^(e i) * exp(d i)) = 4^E * exp(0) = 4^E, so (s^2)^m ≤ 4^(E + m) ≤ (sLast^2)^m!
    have hs_le_last : s ≤ sGrid.getLast hgrid_nonempty := by
      have hprod_le : (s ^ 2 / 4) ^ m ≤ ∏ i : Fin m, ((4 : ℝ) ^ (e i) * Real.exp (d i)) := by
        have hgen : ∀ S : Finset (Fin m), (∏ _i ∈ S, (s ^ 2 / 4)) ≤
            ∏ i ∈ S, ((4 : ℝ) ^ (e i) * Real.exp (d i)) := by
          intro S
          refine Finset.induction_on S (by simp) ?_
          intro a S ha ih
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hlb a) ih (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
        have hconst : (∏ _i : Fin m, (s ^ 2 / 4)) = (s ^ 2 / 4) ^ m := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← hconst]
        exact hgen Finset.univ
      have hprod_eq : (∏ i : Fin m, ((4 : ℝ) ^ (e i) * Real.exp (d i))) = (4 : ℝ) ^ E := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsumE, ← Real.exp_sum, hsum0, Real.exp_zero, mul_one]
      rw [hprod_eq] at hprod_le
      have hpow_le : (s ^ 2) ^ m ≤ (4 : ℝ) ^ (E + m) := by
        rw [div_pow] at hprod_le
        have h1 : (s ^ 2) ^ m ≤ (4 : ℝ) ^ E * (4 : ℝ) ^ m :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ m)).mp hprod_le
        simpa [pow_add] using h1
      have hpow_last : (s ^ 2) ^ m ≤ ((sGrid.getLast hgrid_nonempty) ^ 2) ^ m :=
        hpow_le.trans hgrid_hi
      have hlast_pos := hgrid_pos _ (List.getLast_mem hgrid_nonempty)
      by_contra hlt
      have hgt : sGrid.getLast hgrid_nonempty < s := lt_of_not_ge hlt
      have hsq_gt : (sGrid.getLast hgrid_nonempty) ^ 2 < s ^ 2 := by nlinarith
      have hpow_gt : ((sGrid.getLast hgrid_nonempty) ^ 2) ^ m < (s ^ 2) ^ m :=
        pow_lt_pow_left₀ hsq_gt (by positivity) (by omega)
      linarith
    have hex_k : ∃ k : Nat, ∃ hk : k + 1 < sGrid.length,
        sGrid[k] ≤ s ∧ s ≤ sGrid[k + 1] := by
      have hwalk : ∀ (L : List ℝ) (hne : L ≠ []),
          L.head hne < s → s ≤ L.getLast hne →
          ∃ k : Nat, ∃ hk : k + 1 < L.length, L[k] ≤ s ∧ s ≤ L[k + 1] := by
        intro L
        induction L with
        | nil => intro hne; exact absurd rfl hne
        | cons x xs ih =>
          intro hne hx hlast
          cases xs with
          | nil =>
            simp only [List.head_cons, List.getLast_singleton] at hx hlast
            linarith
          | cons y ys =>
            by_cases hsy : s ≤ y
            · exact ⟨0, by simp, le_of_lt (by simpa using hx), hsy⟩
            · have hgt : y < s := lt_of_not_ge hsy
              have hlast' : s ≤ (y :: ys).getLast (by simp) := by simpa using hlast
              rcases ih (by simp) hgt hlast' with ⟨k, hk, h1, h2⟩
              exact ⟨k + 1, by simpa using hk, h1, h2⟩
      exact hwalk sGrid hgrid_nonempty hgt_head hs_le_last
    rcases hex_k with ⟨k, hk, hlo_k, hhi_k⟩
    have hlag := greedyE_lagrangian_le d e hs hsumE hlb hub
    have hhi_pos : 0 < sGrid[k + 1] := hgrid_pos _ (List.getElem_mem _)
    have hsq_hi : s ^ 2 ≤ (sGrid[k + 1]) ^ 2 := by nlinarith
    have hE_nn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    have hint := hgrid_intervals k hk s hlo_k hhi_k
    nlinarith

#print axioms psiH_anti_s
#print axioms greedyP_lagrangian_le
#print axioms greedyE_lagrangian_le
#print axioms checkFarkasLinear_sound
#print axioms w4_dl_bound_of_tGrid
#print axioms w4_dx_bound_of_sGrid

end HermiteSVP.W4.FarkasVerifier
