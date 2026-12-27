import Submission.Bkz.BkzChernoffFarkas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Global Convexity of `d ↦ log(θ_3(c · e^d))` & Pure-`Nat` Endpoint Certifier (`Theta3Convex`)

Proves two key results for zero-slack convex-secant Chernoff certificates:
1. **`convexOn_log_theta3_exp`**: `d ↦ Real.log (theta3 (Real.exp d))` is globally convex on `ℝ`.
   Proof:
   - On `Ioi 1` (`e^d > e > 2.718`), term-by-term differentiation gives `h(d) = ∑ exp(-e^d (n+1)^2)`,
     `f' = 2 h₁ / (1 + 2 h)`, `f'' = (2 h₂ (1 + 2 h) - (2 h₁)²) / (1 + 2 h)² ≥ 0` via Cauchy–Schwarz
     and `(n+1)² e^d - 1 - 2 h(d) ≥ e - 1 - 2 h(1) > 1.5 > 0`.
   - On `Iio (2 log π - 1)` (`≈ 1.289`), `theta3_eq_dual` gives `f(d) = (log π - d) / 2 + f(2 log π - d)`,
     reflecting into `Ioi 1` with identical derivative on the open overlap `Ioo 1 (2 log π - 1)`.
   - `convexOn_of_hasDerivWithinAt2_nonneg convex_univ` concludes global convexity on `ℝ`!
2. **`checkThetaEndNat` & `checkThetaEndNat_sound`**: pure-`Nat` verifier certifying
   `Real.log (theta3 (c * Real.exp ((dShift - CUT_SHIFT) / 2^24))) ≤ fUB24 / 2^24` using
   `.direct` (`u ≥ 1`) or `.dual` (`u ≤ 5`, via `theta3_eq_dual`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.Theta3Convex

open scoped BigOperators
open Set HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas

/-! ## Section 1: Term-by-Term `C^2` Regularity & `f'' ≥ 0` on `Ioi 1` -/

private noncomputable def gTerm (n : ℕ) (d : ℝ) : ℝ :=
  Real.exp (-Real.exp d * ((n + 1 : ℕ) : ℝ) ^ 2)

private noncomputable def gTerm1 (n : ℕ) (d : ℝ) : ℝ :=
  -(((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d) * gTerm n d

private noncomputable def gTerm2 (n : ℕ) (d : ℝ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d) * ((((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d) - 1) * gTerm n d

private lemma hasDerivAt_gTerm (n : ℕ) (d : ℝ) : HasDerivAt (gTerm n) (gTerm1 n d) d := by
  unfold gTerm1 gTerm
  have h1 : HasDerivAt (fun x => -Real.exp x * ((n + 1 : ℕ) : ℝ) ^ 2)
      (-Real.exp d * ((n + 1 : ℕ) : ℝ) ^ 2) d :=
    (Real.hasDerivAt_exp d).neg.mul_const _
  convert h1.exp using 1
  ring

private lemma hasDerivAt_gTerm1 (n : ℕ) (d : ℝ) : HasDerivAt (gTerm1 n) (gTerm2 n d) d := by
  unfold gTerm1 gTerm2
  have hA : HasDerivAt (fun x => -(((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp x))
      (-(((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d)) d :=
    ((Real.hasDerivAt_exp d).const_mul _).neg
  have hB : HasDerivAt (gTerm n) (gTerm1 n d) d := hasDerivAt_gTerm n d
  convert hA.mul hB using 1
  unfold gTerm1; ring

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith

private lemma gTerm_le_geom {d : ℝ} (hd : 1 ≤ d) (n : ℕ) :
    gTerm n d ≤ Real.exp (-2 * (n + 1 : ℝ)) := by
  unfold gTerm
  apply Real.exp_le_exp.mpr
  have he : (2 : ℝ) ≤ Real.exp d := two_le_exp_one.trans (Real.exp_le_exp.mpr hd)
  have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_self (n + 1)
    exact_mod_cast (by simp [pow_two] : n + 1 ≤ (n + 1) ^ 2)
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [← hcast]
  nlinarith

private lemma poly_mul_exp_neg_two_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-2 * (n + 1 : ℝ)) ≤ C * (Real.exp (-1)) ^ n := by
  have h_le : ∀ m : ℕ, ∀ x : ℝ, 0 ≤ x → x ^ m ≤ (m.factorial : ℝ) * Real.exp x := fun m x hx => by
    have h := Real.pow_div_factorial_le_exp x hx m
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    exact ((div_le_iff₀ hfac).mp h).trans_eq (mul_comm _ _)
  refine ⟨(k.factorial : ℝ), Nat.cast_nonneg _, fun n => ?_⟩
  have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 := h_le k ((n + 1 : ℕ) : ℝ) hnn
  have hexp : Real.exp ((n + 1 : ℕ) : ℝ) * Real.exp (-2 * (n + 1 : ℝ)) ≤ (Real.exp (-1)) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast; linarith
  calc ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-2 * (n + 1 : ℝ))
      ≤ ((k.factorial : ℝ) * Real.exp ((n + 1 : ℕ) : ℝ)) * Real.exp (-2 * (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * (Real.exp ((n + 1 : ℕ) : ℝ) * Real.exp (-2 * (n + 1 : ℝ))) := by ring
    _ ≤ (k.factorial : ℝ) * (Real.exp (-1)) ^ n :=
        mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)

private lemma summable_exp_neg_one_pow : Summable (fun n : ℕ => (Real.exp (-1)) ^ n) :=
  summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))

private lemma summable_gTerm {d : ℝ} (hd : 1 ≤ d) : Summable (fun n => gTerm n d) :=
  Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun n => (gTerm_le_geom hd n).trans (by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr; linarith))
    summable_exp_neg_one_pow

private lemma summable_gTerm1 {d : ℝ} (hd : 1 ≤ d) : Summable (fun n => gTerm1 n d) := by
  obtain ⟨C, hC, hbd⟩ := poly_mul_exp_neg_two_le 2
  refine Summable.of_norm_bounded (g := fun n => (C * Real.exp d) * (Real.exp (-1)) ^ n)
    (summable_exp_neg_one_pow.mul_left _) fun n => ?_
  unfold gTerm1
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (show 0 < gTerm n d from Real.exp_pos _)]
  calc ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d * gTerm n d
      ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d * Real.exp (-2 * (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (gTerm_le_geom hd n) (by positivity)
    _ = Real.exp d * (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * (n + 1 : ℝ))) := by ring
    _ ≤ Real.exp d * (C * (Real.exp (-1)) ^ n) :=
        mul_le_mul_of_nonneg_left (hbd n) (Real.exp_pos _).le
    _ = C * Real.exp d * (Real.exp (-1)) ^ n := by ring

private lemma summable_gTerm2 {d : ℝ} (hd : 1 ≤ d) : Summable (fun n => gTerm2 n d) := by
  obtain ⟨C4, hC4, hbd4⟩ := poly_mul_exp_neg_two_le 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (summable_exp_neg_one_pow.mul_left (C4 * Real.exp d ^ 2))
  · unfold gTerm2
    have he : (2 : ℝ) ≤ Real.exp d := two_le_exp_one.trans (Real.exp_le_exp.mpr hd)
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
      exact_mod_cast this
    have hsub : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d - 1 := by nlinarith
    exact mul_nonneg (mul_nonneg (by positivity) hsub) (Real.exp_pos _).le
  · unfold gTerm2
    have hsub : ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d - 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d := by linarith
    have hstep1 : (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d) * ((((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d) - 1) * gTerm n d ≤
        (((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp d ^ 2) * Real.exp (-2 * (n + 1 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hsub (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d by positivity)
      have hmul2 := mul_le_mul hmul (gTerm_le_geom hd n) (Real.exp_pos _).le (by positivity)
      exact hmul2.trans_eq (by ring)
    calc gTerm2 n d ≤ Real.exp d ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-2 * (n + 1 : ℝ))) := by
          unfold gTerm2; linarith
      _ ≤ Real.exp d ^ 2 * (C4 * (Real.exp (-1)) ^ n) :=
          mul_le_mul_of_nonneg_left (hbd4 n) (by positivity)
      _ = C4 * Real.exp d ^ 2 * (Real.exp (-1)) ^ n := by ring

private noncomputable def hSum (d : ℝ) : ℝ := ∑' n : ℕ, gTerm n d
private noncomputable def hSum1 (d : ℝ) : ℝ := ∑' n : ℕ, gTerm1 n d
private noncomputable def hSum2 (d : ℝ) : ℝ := ∑' n : ℕ, gTerm2 n d

private lemma hasDerivAt_hSum {d : ℝ} (hd : 1 < d) : HasDerivAt hSum (hSum1 d) d := by
  let M : ℝ := d + 1
  obtain ⟨C, hC, hbd⟩ := poly_mul_exp_neg_two_le 2
  have hd_mem : d ∈ Ioo (1 : ℝ) M := ⟨hd, by dsimp [M]; linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected
    (u := fun n => (C * Real.exp M) * (Real.exp (-1)) ^ n)
    (summable_exp_neg_one_pow.mul_left _)
    isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => hasDerivAt_gTerm n y)
    (fun n y hy => by
      unfold gTerm1
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (show 0 < gTerm n y from Real.exp_pos _)]
      have hyM : Real.exp y ≤ Real.exp M := Real.exp_le_exp.mpr hy.2.le
      calc ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp y * gTerm n y
          ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp M * Real.exp (-2 * (n + 1 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hyM (by positivity))
              (gTerm_le_geom hy.1.le n) (Real.exp_pos _).le (by positivity)
        _ = Real.exp M * (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * (n + 1 : ℝ))) := by ring
        _ ≤ Real.exp M * (C * (Real.exp (-1)) ^ n) :=
            mul_le_mul_of_nonneg_left (hbd n) (Real.exp_pos _).le
        _ = C * Real.exp M * (Real.exp (-1)) ^ n := by ring)
    hd_mem (summable_gTerm hd.le) hd_mem

private lemma hasDerivAt_hSum1 {d : ℝ} (hd : 1 < d) : HasDerivAt hSum1 (hSum2 d) d := by
  let M : ℝ := d + 1
  obtain ⟨C4, hC4, hbd4⟩ := poly_mul_exp_neg_two_le 4
  have hd_mem : d ∈ Ioo (1 : ℝ) M := ⟨hd, by dsimp [M]; linarith⟩
  exact hasDerivAt_tsum_of_isPreconnected
    (u := fun n => (C4 * Real.exp M ^ 2) * (Real.exp (-1)) ^ n)
    (summable_exp_neg_one_pow.mul_left _)
    isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => hasDerivAt_gTerm1 n y)
    (fun n y hy => by
      unfold gTerm2
      have he : (2 : ℝ) ≤ Real.exp y := two_le_exp_one.trans (Real.exp_le_exp.mpr hy.1.le)
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
        exact_mod_cast this
      have hnn : 0 ≤ (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp y) * ((((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp y) - 1) * gTerm n y :=
        mul_nonneg (mul_nonneg (by positivity) (by nlinarith)) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hyM : Real.exp y ≤ Real.exp M := Real.exp_le_exp.mpr hy.2.le
      have hsub : ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp y - 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp y := by linarith
      have hsq : Real.exp y ^ 2 ≤ Real.exp M ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hyM 2
      have hstep : (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp y) * ((((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp y) - 1) * gTerm n y ≤
          Real.exp M ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-2 * (n + 1 : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_left hsub (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp y by positivity)
        have hmul2 := mul_le_mul hmul (gTerm_le_geom hy.1.le n) (Real.exp_pos _).le (by positivity)
        have hmul3 : (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp y) * (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp y) * Real.exp (-2 * (n + 1 : ℝ)) =
            Real.exp y ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-2 * (n + 1 : ℝ))) := by ring
        have hmul4 := mul_le_mul_of_nonneg_right hsq (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-2 * (n + 1 : ℝ)) by positivity)
        linarith
      exact hstep.trans (by
        have := mul_le_mul_of_nonneg_left (hbd4 n) (by positivity : (0 : ℝ) ≤ Real.exp M ^ 2)
        linarith))
    hd_mem (summable_gTerm1 hd.le) hd_mem

private lemma hSum_nonneg (d : ℝ) : 0 ≤ hSum d :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

private lemma hSum_le_half {d : ℝ} (hd : 1 ≤ d) : 2 * hSum d ≤ (1 : ℝ) / 2 := by
  have hth : 1 + 2 * hSum d = theta3 (Real.exp d) := (theta3_eq_one_add_two_pos (Real.exp_pos d)).symm
  have hdir := theta3_le_of_exp_lower (a := Real.exp d) (E := 7) (Real.exp_pos d) (by norm_num) (by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := two_le_exp_one
    have he_d : (2 : ℝ) ≤ Real.exp d := he1.trans (Real.exp_le_exp.mpr hd)
    have h7 : (7 : ℝ) ≤ Real.exp 2 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    exact h7.trans (Real.exp_le_exp.mpr he_d))
  have hnum : 2 * (7 : ℝ) ^ 2 / ((7 : ℝ) ^ 3 - 1) ≤ (1 : ℝ) / 2 := by norm_num
  linarith

private lemma tsum_cauchy_schwarz_gTerm {d : ℝ} (hd : 1 ≤ d) :
    (hSum1 d) ^ 2 ≤ (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d) ^ 2 * gTerm n d) * hSum d := by
  let a : ℕ → ℝ := fun n => (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d)
  have hSa2 : Summable (fun n => (a n) ^ 2 * gTerm n d) := by
    obtain ⟨C4, hC4, hbd4⟩ := poly_mul_exp_neg_two_le 4
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (fun n => ?_)
      (summable_exp_neg_one_pow.mul_left (C4 * Real.exp d ^ 2))
    have h1 := mul_le_mul_of_nonneg_left (gTerm_le_geom hd n) (show (0 : ℝ) ≤ (a n) ^ 2 by positivity)
    have h2 : (a n) ^ 2 * Real.exp (-2 * (n + 1 : ℝ)) =
        Real.exp d ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-2 * (n + 1 : ℝ))) := by dsimp [a]; ring
    have h3 := mul_le_mul_of_nonneg_left (hbd4 n) (by positivity : (0 : ℝ) ≤ Real.exp d ^ 2)
    linarith
  have hSg : Summable (fun n => gTerm n d) := summable_gTerm hd
  have hSa1 : Summable (fun n => a n * gTerm n d) := by
    have h := (summable_gTerm1 hd).neg
    refine h.congr fun n => ?_; unfold gTerm1; dsimp [a]; ring
  set A2 : ℝ := ∑' n, (a n) ^ 2 * gTerm n d
  set A1 : ℝ := ∑' n, a n * gTerm n d
  set A0 : ℝ := hSum d
  have hA0_nn : 0 ≤ A0 := hSum_nonneg d
  have hA1_eq : hSum1 d = -A1 := by
    unfold hSum1 gTerm1; dsimp [A1, a]
    rw [← tsum_neg]; congr 1; ext n; ring
  have hquad : ∀ t : ℝ, 0 ≤ A2 + 2 * t * A1 + t ^ 2 * A0 := fun t => by
    have hsum_t : Summable (fun n => (a n + t) ^ 2 * gTerm n d) := by
      have h1 := (hSa2.add (hSa1.mul_left (2 * t))).add (hSg.mul_left (t ^ 2))
      exact h1.congr fun n => by ring
    have heq : ∑' n, (a n + t) ^ 2 * gTerm n d = A2 + 2 * t * A1 + t ^ 2 * A0 := by
      have h1 : (fun n => (a n + t) ^ 2 * gTerm n d) =
          fun n => ((a n) ^ 2 * gTerm n d + 2 * t * (a n * gTerm n d)) + t ^ 2 * gTerm n d := by
        ext n; ring
      rw [h1, hSa2.add (hSa1.mul_left (2 * t)) |>.tsum_add (hSg.mul_left (t ^ 2)),
          hSa2.tsum_add (hSa1.mul_left (2 * t)), tsum_mul_left, tsum_mul_left]
      rfl
    rw [← heq]
    exact tsum_nonneg fun n => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  by_cases hA0 : A0 = 0
  · have hA1_0 : A1 = 0 := by
      by_contra hne
      have hq := hquad (-(A2 + 1) / (2 * A1))
      rw [hA0, mul_zero, add_zero] at hq
      have hne2 : 2 * A1 ≠ 0 := mul_ne_zero two_ne_zero hne
      have : A2 + 2 * (-(A2 + 1) / (2 * A1)) * A1 = -1 := by field_simp [hne2]; ring
      linarith
    rw [hA1_eq, hA1_0, hA0]; norm_num
  · have hA0_pos : 0 < A0 := lt_of_le_of_ne hA0_nn (Ne.symm hA0)
    have hq := hquad (-A1 / A0)
    have hsimp : A2 + 2 * (-A1 / A0) * A1 + (-A1 / A0) ^ 2 * A0 = (A2 * A0 - A1 ^ 2) / A0 := by
      field_simp [hA0_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at hq
    rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [hA1_eq]; nlinarith
    · linarith

private noncomputable def fLogTheta (d : ℝ) : ℝ := Real.log (theta3 (Real.exp d))
private noncomputable def fR1 (d : ℝ) : ℝ := (2 * hSum1 d) / (1 + 2 * hSum d)
private noncomputable def fR2 (d : ℝ) : ℝ :=
  (2 * hSum2 d * (1 + 2 * hSum d) - (2 * hSum1 d) ^ 2) / (1 + 2 * hSum d) ^ 2

private lemma fR2_nonneg {d : ℝ} (hd : 1 ≤ d) : 0 ≤ fR2 d := by
  unfold fR2
  refine div_nonneg ?_ (sq_nonneg _)
  let a : ℕ → ℝ := fun n => (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp d)
  have hSa2 : Summable (fun n => (a n) ^ 2 * gTerm n d) := by
    obtain ⟨C4, hC4, hbd4⟩ := poly_mul_exp_neg_two_le 4
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (fun n => ?_)
      (summable_exp_neg_one_pow.mul_left (C4 * Real.exp d ^ 2))
    have h1 := mul_le_mul_of_nonneg_left (gTerm_le_geom hd n) (show (0 : ℝ) ≤ (a n) ^ 2 by positivity)
    have h2 : (a n) ^ 2 * Real.exp (-2 * (n + 1 : ℝ)) =
        Real.exp d ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-2 * (n + 1 : ℝ))) := by dsimp [a]; ring
    have h3 := mul_le_mul_of_nonneg_left (hbd4 n) (by positivity : (0 : ℝ) ≤ Real.exp d ^ 2)
    linarith
  have hSa1 : Summable (fun n => a n * gTerm n d) := by
    have h := (summable_gTerm1 hd).neg
    refine h.congr fun n => ?_; unfold gTerm1; dsimp [a]; ring
  set A2 : ℝ := ∑' n, (a n) ^ 2 * gTerm n d
  set A1 : ℝ := ∑' n, a n * gTerm n d
  have hh2_eq : hSum2 d = A2 - A1 := by
    unfold hSum2 gTerm2; dsimp [A2, A1, a]
    rw [← hSa2.tsum_sub hSa1]
    congr 1; ext n; ring
  have hcs := tsum_cauchy_schwarz_gTerm hd
  have hh_half := hSum_le_half hd
  have hA2_ge : A2 ≥ (2 : ℝ) * A1 := by
    dsimp [A2, A1]
    rw [← tsum_mul_left]
    refine (hSa1.mul_left 2).tsum_le_tsum (fun n => ?_) hSa2
    have he : (2 : ℝ) ≤ Real.exp d := two_le_exp_one.trans (Real.exp_le_exp.mpr hd)
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
      exact_mod_cast this
    have ha2 : (2 : ℝ) ≤ a n := by dsimp [a]; nlinarith
    have hgn : 0 ≤ gTerm n d := (Real.exp_pos _).le
    have ha_nn : 0 ≤ a n := by linarith
    have hsq : 2 * a n ≤ a n ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hsq hgn
    linarith
  have hA1_nn : 0 ≤ A1 := tsum_nonneg fun n => mul_nonneg (by dsimp [a]; positivity) (Real.exp_pos _).le
  have hcs' : (hSum1 d) ^ 2 ≤ A2 * hSum d := hcs
  rw [hh2_eq]
  nlinarith

private lemma hasDerivAt_fLogTheta_right {d : ℝ} (hd : 1 < d) :
    HasDerivAt fLogTheta (fR1 d) d := by
  have hpos : 0 < 1 + 2 * hSum d := by linarith [hSum_nonneg d]
  have hden : HasDerivAt (fun x => 1 + 2 * hSum x) (2 * hSum1 d) d := by
    have h := (hasDerivAt_hSum hd).const_mul 2
    simpa using h.const_add 1
  have hlog : HasDerivAt (fun x => Real.log (1 + 2 * hSum x)) (fR1 d) d := by
    unfold fR1; exact hden.log hpos.ne'
  refine hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  unfold fLogTheta hSum gTerm
  rw [theta3_eq_one_add_two_pos (Real.exp_pos x)]

private lemma hasDerivAt_fR1_right {d : ℝ} (hd : 1 < d) :
    HasDerivAt fR1 (fR2 d) d := by
  have hpos : 0 < 1 + 2 * hSum d := by linarith [hSum_nonneg d]
  have hnum : HasDerivAt (fun x => 2 * hSum1 x) (2 * hSum2 d) d :=
    (hasDerivAt_hSum1 hd).const_mul 2
  have hden : HasDerivAt (fun x => 1 + 2 * hSum x) (2 * hSum1 d) d := by
    have h := (hasDerivAt_hSum hd).const_mul 2
    simpa using h.const_add 1
  unfold fR1 fR2
  exact (hnum.div hden hpos.ne').congr_deriv (by ring)

/-! ## Section 2: Jacobi Modular Reflection & Global Convexity on `ℝ` -/

private lemma two_log_pi_gt_two : (2 : ℝ) < 2 * Real.log Real.pi := by
  have hpi : Real.exp 1 < Real.pi := by
    have h1 : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have h2 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hlog : (1 : ℝ) < Real.log Real.pi := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hpi
  linarith

private lemma fLogTheta_symm (d : ℝ) :
    fLogTheta d = (Real.log Real.pi - d) / 2 + fLogTheta (2 * Real.log Real.pi - d) := by
  unfold fLogTheta
  have hpi : 0 < Real.pi := Real.pi_pos
  have hed : 0 < Real.exp d := Real.exp_pos d
  rw [theta3_eq_dual hed]
  have hth_pos : 0 < theta3 (Real.pi ^ 2 / Real.exp d) := by
    rw [theta3_eq_one_add_two_pos (div_pos (sq_pos_of_pos hpi) hed)]
    have : 0 ≤ ∑' n : ℕ, Real.exp (-(Real.pi ^ 2 / Real.exp d) * ((n + 1 : ℕ) : ℝ) ^ 2) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    linarith
  have hsq_pos : 0 < Real.sqrt (Real.pi / Real.exp d) := Real.sqrt_pos.mpr (div_pos hpi hed)
  rw [Real.log_mul hsq_pos.ne' hth_pos.ne', Real.log_sqrt (div_pos hpi hed).le,
      Real.log_div hpi.ne' hed.ne', Real.log_exp]
  congr 2
  rw [Real.exp_sub, mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log hpi,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private noncomputable def fGlobal1 (d : ℝ) : ℝ :=
  if 1 < d then fR1 d else -1 / 2 - fR1 (2 * Real.log Real.pi - d)

private noncomputable def fGlobal2 (d : ℝ) : ℝ :=
  if 1 < d then fR2 d else fR2 (2 * Real.log Real.pi - d)

private lemma hasDerivAt_fLogTheta_left {d : ℝ} (hd : d < 2 * Real.log Real.pi - 1) :
    HasDerivAt fLogTheta (-1 / 2 - fR1 (2 * Real.log Real.pi - d)) d := by
  have href : 1 < 2 * Real.log Real.pi - d := by linarith
  have hlin : HasDerivAt (fun x : ℝ => (Real.log Real.pi - x) / 2) (-1 / 2) d :=
    (((hasDerivAt_const d (Real.log Real.pi)).sub (hasDerivAt_id d)).div_const 2).congr_deriv (by ring)
  have hinner : HasDerivAt (fun x : ℝ => 2 * Real.log Real.pi - x) (-1) d :=
    ((hasDerivAt_const d (2 * Real.log Real.pi)).sub (hasDerivAt_id d)).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun x : ℝ => fLogTheta (2 * Real.log Real.pi - x))
      (-fR1 (2 * Real.log Real.pi - d)) d :=
    ((hasDerivAt_fLogTheta_right href).comp d hinner).congr_deriv (by ring)
  have hadd : HasDerivAt (fun x : ℝ => (Real.log Real.pi - x) / 2 + fLogTheta (2 * Real.log Real.pi - x))
      (-1 / 2 - fR1 (2 * Real.log Real.pi - d)) d :=
    (hlin.add hcomp).congr_deriv (by ring)
  exact hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => fLogTheta_symm x)

private lemma hasDerivAt_fGlobal1_left {d : ℝ} (hd : d < 2 * Real.log Real.pi - 1) :
    HasDerivAt (fun x : ℝ => -1 / 2 - fR1 (2 * Real.log Real.pi - x)) (fR2 (2 * Real.log Real.pi - d)) d := by
  have href : 1 < 2 * Real.log Real.pi - d := by linarith
  have hinner : HasDerivAt (fun x : ℝ => 2 * Real.log Real.pi - x) (-1) d :=
    ((hasDerivAt_const d (2 * Real.log Real.pi)).sub (hasDerivAt_id d)).congr_deriv (by ring)
  have hcomp := (hasDerivAt_fR1_right href).comp d hinner
  have hsub := (hasDerivAt_const d (-1 / 2 : ℝ)).sub hcomp
  exact hsub.congr_deriv (by ring)

private lemma fGlobal1_eq_left {x : ℝ} (hx : x < 2 * Real.log Real.pi - 1) :
    fGlobal1 x = -1 / 2 - fR1 (2 * Real.log Real.pi - x) := by
  unfold fGlobal1
  split_ifs with h1
  · exact (hasDerivAt_fLogTheta_right h1).unique (hasDerivAt_fLogTheta_left hx)
  · rfl

private lemma hasDerivAt_fLogTheta_all (d : ℝ) : HasDerivAt fLogTheta (fGlobal1 d) d := by
  by_cases h1 : 1 < d
  · simpa [fGlobal1, h1] using hasDerivAt_fLogTheta_right h1
  · have hlt : d < 2 * Real.log Real.pi - 1 := by linarith [two_log_pi_gt_two]
    simpa [fGlobal1, h1] using hasDerivAt_fLogTheta_left hlt

private lemma hasDerivAt_fGlobal1_all (d : ℝ) : HasDerivAt fGlobal1 (fGlobal2 d) d := by
  by_cases h1 : 1 < d
  · have hev : fGlobal1 =ᶠ[nhds d] fR1 := by
      filter_upwards [isOpen_Ioi.mem_nhds (show d ∈ Ioi (1 : ℝ) from h1)] with x hx
      simp [fGlobal1, mem_Ioi.mp hx]
    simpa [fGlobal2, h1] using (hasDerivAt_fR1_right h1).congr_of_eventuallyEq hev
  · have hlt : d < 2 * Real.log Real.pi - 1 := by linarith [two_log_pi_gt_two]
    have hev : fGlobal1 =ᶠ[nhds d] (fun x => -1 / 2 - fR1 (2 * Real.log Real.pi - x)) := by
      filter_upwards [isOpen_Iio.mem_nhds (show d ∈ Iio (2 * Real.log Real.pi - 1) from hlt)] with x hx
      exact fGlobal1_eq_left (mem_Iio.mp hx)
    simpa [fGlobal2, h1] using (hasDerivAt_fGlobal1_left hlt).congr_of_eventuallyEq hev

/-- **Global Convexity Theorem**: `d ↦ log(θ_3(e^d))` is convex on the entire real line `ℝ`. -/
theorem convexOn_log_theta3_exp :
    ConvexOn ℝ Set.univ (fun d : ℝ => Real.log (theta3 (Real.exp d))) := by
  change ConvexOn ℝ Set.univ fLogTheta
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun d _ => (hasDerivAt_fLogTheta_all d).continuousAt.continuousWithinAt)
    (fun d _ => (hasDerivAt_fLogTheta_all d).hasDerivWithinAt)
    (fun d _ => (hasDerivAt_fGlobal1_all d).hasDerivWithinAt)
    (fun d _ => ?_)
  unfold fGlobal2
  split_ifs with h1
  · exact fR2_nonneg h1.le
  · exact fR2_nonneg (by linarith [two_log_pi_gt_two])

/-- Translation invariance: for any `c > 0`, `d ↦ log(θ_3(c · e^d))` is globally convex on `ℝ`. -/
theorem convexOn_log_theta3_mul_exp {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ Set.univ (fun d : ℝ => Real.log (theta3 (c * Real.exp d))) := by
  have heq : (fun d : ℝ => Real.log (theta3 (c * Real.exp d))) =
      fun d => Real.log (theta3 (Real.exp (d + Real.log c))) := by
    funext d; rw [Real.exp_add, Real.exp_log hc, mul_comm]
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := convexOn_log_theta3_exp.2 (mem_univ (x + Real.log c)) (mem_univ (y + Real.log c)) ha hb hab
  have hlin : a • (x + Real.log c) + b • (y + Real.log c) = (a • x + b • y) + Real.log c := by
    simp only [smul_eq_mul]
    calc a * (x + Real.log c) + b * (y + Real.log c) = (a * x + b * y) + (a + b) * Real.log c := by ring
      _ = (a * x + b * y) + Real.log c := by rw [hab, one_mul]
  rwa [hlin] at h

/-- **Exact Secant Upper Bound**: for any `c > 0`, `lo ≤ d ≤ hi`, and affine majorant
`b - sl * d` lying at or above `f(lo)` and `f(hi)`, we have `log(θ_3(c · e^d)) ≤ b - sl * d`. -/
theorem log_theta3_secant_le {c lo hi d fLo fHi sl b : ℝ} (hc : 0 < c)
    (hlo : lo ≤ d) (hhi : d ≤ hi)
    (hfLo : Real.log (theta3 (c * Real.exp lo)) ≤ fLo)
    (hfHi : Real.log (theta3 (c * Real.exp hi)) ≤ fHi)
    (hL : fLo + sl * lo ≤ b) (hR : fHi + sl * hi ≤ b) :
    Real.log (theta3 (c * Real.exp d)) ≤ b - sl * d := by
  by_cases heq : lo = hi
  · have hdeq : d = lo := by linarith
    rw [hdeq]; linarith
  · have hlt : lo < hi := lt_of_le_of_ne (hlo.trans hhi) heq
    have hdiff : 0 < hi - lo := by linarith
    let t : ℝ := (d - lo) / (hi - lo)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hdiff.le
    have ht1 : 0 ≤ 1 - t := by dsimp [t]; rw [sub_nonneg, div_le_one hdiff]; linarith
    have hsum : (1 - t) + t = 1 := by ring
    have hcomb : (1 - t) • lo + t • hi = d := by
      simp only [smul_eq_mul]; dsimp [t]; field_simp [hdiff.ne']; ring
    have hconv := (convexOn_log_theta3_mul_exp hc).2 (mem_univ lo) (mem_univ hi) ht1 ht0 hsum
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have h1 : (1 - t) * Real.log (theta3 (c * Real.exp lo)) + t * Real.log (theta3 (c * Real.exp hi)) ≤
        (1 - t) * fLo + t * fHi :=
      add_le_add (mul_le_mul_of_nonneg_left hfLo ht1) (mul_le_mul_of_nonneg_left hfHi ht0)
    have h2 : (1 - t) * fLo + t * fHi ≤ (1 - t) * (b - sl * lo) + t * (b - sl * hi) :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) ht1) (mul_le_mul_of_nonneg_left (by linarith) ht0)
    have h3 : (1 - t) * (b - sl * lo) + t * (b - sl * hi) = b - sl * d := by
      have hmul : (1 - t) * lo + t * hi = d := by simpa [smul_eq_mul] using hcomb
      calc (1 - t) * (b - sl * lo) + t * (b - sl * hi)
          = b - sl * ((1 - t) * lo + t * hi) := by ring
        _ = b - sl * d := by rw [hmul]
    linarith

/-! ## Section 3: Pure-`Nat` Endpoint Certifier `checkThetaEndNat` -/

def CUT_SHIFT_C : Nat := 536870912

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl

private lemma e_lower_rat : ((2718281828 : ℝ) / 1000000000) ≤ Real.exp 1 := by
  have h1 := expLowerRat_le_exp (by norm_num : (0 : Rat) ≤ (1 : Rat) / 4) 9
  have h1_nn : (0 : ℝ) ≤ (expLowerRat 9 ((1 : Rat) / 4) : ℝ) := by
    have : (0 : Rat) ≤ expLowerRat 9 ((1 : Rat) / 4) := by
      norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
    exact_mod_cast this
  have hpow := pow_le_pow_left₀ h1_nn h1 4
  have hrat : (2718281828 : Rat) / 1000000000 ≤ (expLowerRat 9 ((1 : Rat) / 4)) ^ 4 := by
    norm_num [expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have hratR : ((2718281828 : ℝ) / 1000000000) ≤ ((expLowerRat 9 ((1 : Rat) / 4) : ℝ)) ^ 4 := by
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hrat
  have hexp4 : (Real.exp (((1 : Rat) / 4 : Rat) : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  exact hratR.trans (hpow.trans_eq hexp4)

/-- 7-term Taylor lower numerator for `exp(r / D)` (`0 ≤ r < D`, exact `720 * D^6` denominator). -/
def expRemLowerNum (r D : Nat) : Nat :=
  let d2 := Nat.mul D D
  let d3 := Nat.mul d2 D
  let d4 := Nat.mul d2 d2
  let d5 := Nat.mul d4 D
  let d6 := Nat.mul d3 d3
  let r2 := Nat.mul r r
  let r3 := Nat.mul r2 r
  let r4 := Nat.mul r2 r2
  let r5 := Nat.mul r4 r
  let r6 := Nat.mul r3 r3
  Nat.add (Nat.mul 720 d6)
    (Nat.add (Nat.mul (Nat.mul 720 r) d5)
      (Nat.add (Nat.mul (Nat.mul 360 r2) d4)
        (Nat.add (Nat.mul (Nat.mul 120 r3) d3)
          (Nat.add (Nat.mul (Nat.mul 30 r4) d2)
            (Nat.add (Nat.mul (Nat.mul 6 r5) D) r6)))))

/-- Pure-`Nat` lower-bound check certifying `lbNum / lbDen ≤ exp(xNum / xDen)` (clamping `q` at `25`). -/
def expLowerCheckNat (xNum xDen lbNum lbDen : Nat) : Bool :=
  if Nat.beq xDen 0 || Nat.beq lbDen 0 then false
  else
    let qFull := Nat.div xNum xDen
    if Nat.ble 25 qFull then
      -- For `x ≥ 25`, `exp(x) ≥ 7 * 10^10`!
      Nat.ble lbNum (Nat.mul 70000000000 lbDen)
    else
      let r := Nat.mod xNum xDen
      let d3 := Nat.mul (Nat.mul xDen xDen) xDen
      let d6 := Nat.mul d3 d3
      let lhs := Nat.mul lbNum (Nat.mul (Nat.pow 1000000000 qFull) (Nat.mul 720 d6))
      let rhs := Nat.mul lbDen (Nat.mul (Nat.pow 2718281828 qFull) (expRemLowerNum r xDen))
      Nat.ble lhs rhs

private theorem expRemLowerNum_le_exp {r D : Nat} (hD : 0 < D) :
    ((expRemLowerNum r D : ℝ) / (720 * (D : ℝ) ^ 6)) ≤ Real.exp ((r : ℝ) / (D : ℝ)) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsum := Real.sum_le_exp_of_nonneg (div_nonneg (Nat.cast_nonneg r) hDR.le) 7
  have heq : ((expRemLowerNum r D : ℝ) / (720 * (D : ℝ) ^ 6)) =
      ∑ i ∈ Finset.range 7, ((r : ℝ) / (D : ℝ)) ^ i / (i.factorial : ℝ) := by
    unfold expRemLowerNum
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      nat_add_eq, nat_mul_eq]
    push_cast
    field_simp [hDR.ne']
    ring
  rwa [heq]

theorem expLowerCheckNat_sound {xNum xDen lbNum lbDen : Nat}
    (h : expLowerCheckNat xNum xDen lbNum lbDen = true) :
    0 < xDen ∧ 0 < lbDen ∧ ((lbNum : ℝ) / (lbDen : ℝ)) ≤ Real.exp ((xNum : ℝ) / (xDen : ℝ)) := by
  unfold expLowerCheckNat at h
  by_cases h0 : (Nat.beq xDen 0 || Nat.beq lbDen 0) = true
  · simp [h0] at h
  · have hxD : 0 < xDen := by
      rcases Nat.eq_zero_or_pos xDen with rfl | hp
      · exfalso; simp [Nat.beq] at h0
      · exact hp
    have hlD : 0 < lbDen := by
      rcases Nat.eq_zero_or_pos lbDen with rfl | hp
      · exfalso; simp [Nat.beq] at h0
      · exact hp
    have h0f : (Nat.beq xDen 0 || Nat.beq lbDen 0) = false := by
      cases hc : (Nat.beq xDen 0 || Nat.beq lbDen 0) <;> [rfl; exact absurd hc h0]
    simp only [h0f, Bool.false_eq_true, ↓reduceIte, nat_div_eq, nat_mod_eq] at h
    refine ⟨hxD, hlD, ?_⟩
    have hxDR : (0 : ℝ) < (xDen : ℝ) := Nat.cast_pos.mpr hxD
    have hlDR : (0 : ℝ) < (lbDen : ℝ) := Nat.cast_pos.mpr hlD
    set q := xNum / xDen
    set r := xNum % xDen
    have hqr : (xNum : ℝ) / (xDen : ℝ) = (q : ℝ) + (r : ℝ) / (xDen : ℝ) := by
      have hnat : xNum = xDen * q + r := (Nat.div_add_mod xNum xDen).symm
      have hR : (xNum : ℝ) = (xDen : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hnat
      rw [hR]; field_simp [hxDR.ne']
    by_cases h25 : 25 ≤ q
    · rw [Nat.ble_eq_true_of_le h25] at h; simp only [↓reduceIte] at h
      have hle : lbNum ≤ 70000000000 * lbDen := Nat.le_of_ble_eq_true h
      have hleR : (lbNum : ℝ) / (lbDen : ℝ) ≤ 70000000000 := by
        rw [div_le_iff₀ hlDR]; exact_mod_cast hle
      have he25 : (70000000000 : ℝ) ≤ Real.exp 25 := by
        have h1 : ((2718281828 : ℝ) / 1000000000) ^ 25 ≤ (Real.exp 1) ^ 25 :=
          pow_le_pow_left₀ (by norm_num) e_lower_rat 25
        rw [← Real.exp_nat_mul] at h1
        have hnum : (70000000000 : ℝ) ≤ ((2718281828 : ℝ) / 1000000000) ^ 25 := by
          have h5 : (14841 / 100 : ℝ) ≤ ((2718281828 : ℝ) / 1000000000) ^ 5 := by norm_num
          have h25' := pow_le_pow_left₀ (by norm_num) h5 5
          rw [← pow_mul] at h25'
          exact (by norm_num : (70000000000 : ℝ) ≤ (14841 / 100 : ℝ) ^ 5).trans h25'
        simpa using hnum.trans h1
      have hqR : (25 : ℝ) ≤ (xNum : ℝ) / (xDen : ℝ) := by
        rw [hqr]
        have : (25 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h25
        have : (0 : ℝ) ≤ (r : ℝ) / (xDen : ℝ) := by positivity
        linarith
      exact hleR.trans (he25.trans (Real.exp_le_exp.mpr hqR))
    · have h25f : Nat.ble 25 q = false := by
        cases hb : Nat.ble 25 q
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true hb) h25
      rw [h25f] at h; simp only [Bool.false_eq_true, ↓reduceIte, nat_mul_eq, nat_pow_eq] at h
      have hd6 : xDen * xDen * xDen * (xDen * xDen * xDen) = xDen ^ 6 := by ring
      rw [hd6] at h
      have hle := Nat.le_of_ble_eq_true h
      have hleR : (lbNum : ℝ) * ((1000000000 : ℝ) ^ q * (720 * (xDen : ℝ) ^ 6)) ≤
          (lbDen : ℝ) * ((2718281828 : ℝ) ^ q * (expRemLowerNum r xDen : ℝ)) := by
        exact_mod_cast hle
      have hpow : ((2718281828 : ℝ) / 1000000000) ^ q ≤ Real.exp (q : ℝ) := by
        have h1 := pow_le_pow_left₀ (by norm_num) e_lower_rat q
        rw [← Real.exp_nat_mul] at h1; simpa using h1
      have hrem := expRemLowerNum_le_exp (r := r) hxD
      have hdiv : (lbNum : ℝ) / (lbDen : ℝ) ≤
          ((2718281828 : ℝ) / 1000000000) ^ q * ((expRemLowerNum r xDen : ℝ) / (720 * (xDen : ℝ) ^ 6)) := by
        rw [div_pow, div_mul_div_comm, div_le_div_iff₀ hlDR (by positivity)]
        linarith
      rw [hqr, Real.exp_add]
      exact hdiv.trans (mul_le_mul hpow hrem (by positivity) (Real.exp_pos _).le)

/-- Pure-`Nat` signed-exponent lower check: `lbNum / lbDen ≤ c * exp((dShift - CUT_SHIFT) / 2^24)`. -/
def cMulExpLowerCheck (c dShift lbNum lbDen : Nat) : Bool :=
  if Nat.beq lbDen 0 then false
  else if Nat.ble CUT_SHIFT_C dShift then
    expLowerCheckNat (Nat.sub dShift CUT_SHIFT_C) 16777216 lbNum (Nat.mul c lbDen)
  else
    expMulCheckNat lbNum (Nat.sub CUT_SHIFT_C dShift) 16777216 (Nat.mul c lbDen) 1

private theorem cMulExpLowerCheck_sound {c dShift lbNum lbDen : Nat} (hc : 0 < c)
    (h : cMulExpLowerCheck c dShift lbNum lbDen = true) :
    0 < lbDen ∧ ((lbNum : ℝ) / (lbDen : ℝ)) ≤ (c : ℝ) * Real.exp (((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216) := by
  unfold cMulExpLowerCheck at h
  by_cases h0 : Nat.beq lbDen 0 = true
  · simp [h0] at h
  · have hlD : 0 < lbDen := by rcases Nat.eq_zero_or_pos lbDen with rfl | hp; exact absurd rfl h0; exact hp
    have h0f : Nat.beq lbDen 0 = false := by cases hc' : Nat.beq lbDen 0 <;> [rfl; exact absurd hc' h0]
    simp only [h0f, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨hlD, ?_⟩
    have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    have hlDR : (0 : ℝ) < (lbDen : ℝ) := Nat.cast_pos.mpr hlD
    by_cases hge : CUT_SHIFT_C ≤ dShift
    · rw [Nat.ble_eq_true_of_le hge] at h; simp only [↓reduceIte, nat_sub_eq, nat_mul_eq] at h
      have hs := (expLowerCheckNat_sound h).2.2
      have hsub : ((dShift - CUT_SHIFT_C : Nat) : ℝ) = (dShift : ℝ) - (CUT_SHIFT_C : ℝ) := by
        rw [Nat.cast_sub hge]
      rw [hsub, Nat.cast_mul] at hs
      rw [div_le_iff₀ hlDR]
      have h1 := (div_le_iff₀ (mul_pos hcR hlDR)).mp hs
      linarith
    · have hgf : Nat.ble CUT_SHIFT_C dShift = false := by
        cases hb : Nat.ble CUT_SHIFT_C dShift; rfl; exact absurd (Nat.le_of_ble_eq_true hb) hge
      rw [hgf] at h; simp only [Bool.false_eq_true, ↓reduceIte, nat_sub_eq, nat_mul_eq] at h
      have hs := (expMulCheckNat_sound h).2.2
      have hsub : ((CUT_SHIFT_C - dShift : Nat) : ℝ) = -((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) := by
        rw [Nat.cast_sub (by omega)]; ring
      rw [hsub, neg_div, Real.exp_neg, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, div_one] at hs
      have hexp : 0 < Real.exp (((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216) := Real.exp_pos _
      rw [div_le_iff₀ hlDR]
      have h1 := mul_le_mul_of_nonneg_right hs hexp.le
      rw [mul_assoc, inv_mul_cancel₀ hexp.ne', mul_one] at h1
      linarith

/-- Pure-`Nat` signed-exponent upper check: `c * exp((dShift - CUT_SHIFT) / 2^24) ≤ ubNum / ubDen`. -/
def cMulExpUpperCheck (c dShift ubNum ubDen : Nat) : Bool :=
  if Nat.beq ubDen 0 then false
  else if Nat.ble CUT_SHIFT_C dShift then
    expMulCheckNat (Nat.mul c ubDen) (Nat.sub dShift CUT_SHIFT_C) 16777216 ubNum 1
  else
    expLowerCheckNat (Nat.sub CUT_SHIFT_C dShift) 16777216 (Nat.mul c ubDen) ubNum

private theorem cMulExpUpperCheck_sound {c dShift ubNum ubDen : Nat} (_hc : 0 < c)
    (h : cMulExpUpperCheck c dShift ubNum ubDen = true) :
    0 < ubDen ∧ (c : ℝ) * Real.exp (((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216) ≤ ((ubNum : ℝ) / (ubDen : ℝ)) := by
  unfold cMulExpUpperCheck at h
  by_cases h0 : Nat.beq ubDen 0 = true
  · simp [h0] at h
  · have huD : 0 < ubDen := by rcases Nat.eq_zero_or_pos ubDen with rfl | hp; exact absurd rfl h0; exact hp
    have h0f : Nat.beq ubDen 0 = false := by cases hc' : Nat.beq ubDen 0 <;> [rfl; exact absurd hc' h0]
    simp only [h0f, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨huD, ?_⟩
    have huDR : (0 : ℝ) < (ubDen : ℝ) := Nat.cast_pos.mpr huD
    by_cases hge : CUT_SHIFT_C ≤ dShift
    · rw [Nat.ble_eq_true_of_le hge] at h; simp only [↓reduceIte, nat_sub_eq, nat_mul_eq] at h
      have hs := (expMulCheckNat_sound h).2.2
      have hsub : ((dShift - CUT_SHIFT_C : Nat) : ℝ) = (dShift : ℝ) - (CUT_SHIFT_C : ℝ) := by
        rw [Nat.cast_sub hge]
      rw [hsub, Nat.cast_mul, Nat.cast_one, div_one] at hs
      rw [le_div_iff₀ huDR]; linarith
    · have hgf : Nat.ble CUT_SHIFT_C dShift = false := by
        cases hb : Nat.ble CUT_SHIFT_C dShift; rfl; exact absurd (Nat.le_of_ble_eq_true hb) hge
      rw [hgf] at h; simp only [Bool.false_eq_true, ↓reduceIte, nat_sub_eq, nat_mul_eq] at h
      have hst := expLowerCheckNat_sound h
      have hub_pos : (0 : ℝ) < (ubNum : ℝ) := Nat.cast_pos.mpr hst.2.1
      have hs := hst.2.2
      have hsub : ((CUT_SHIFT_C - dShift : Nat) : ℝ) = -((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) := by
        rw [Nat.cast_sub (by omega)]; ring
      rw [hsub, neg_div, Real.exp_neg, Nat.cast_mul, Nat.cast_ofNat] at hs
      have hexp : 0 < Real.exp (((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216) := Real.exp_pos _
      have h1 := (div_le_iff₀ hub_pos).mp hs
      have h2 := mul_le_mul_of_nonneg_right h1 hexp.le
      rw [mul_right_comm ((Real.exp _)⁻¹), inv_mul_cancel₀ hexp.ne', one_mul] at h2
      rw [le_div_iff₀ huDR]; linarith

/-- Certificate witnessing `log(θ_3(c · e^d)) ≤ fUB24 / 2^24` at a single endpoint `d = (dShift - CUT_SHIFT)/2^24`. -/
inductive ThetaEndCert where
  | direct (uLo24 eNum eDen : Nat)
  | dual (vLo24 eNum eDen : Nat)

/-- Pure-`Nat` verifier for `ThetaEndCert`:
- `.direct uLo24 eNum eDen`: certifies `uLo24/2^24 ≤ c·e^d`, `1 < eNum/eDen ≤ exp(uLo24/2^24)`, and
  `1 + 2·E²/(E³ - 1) ≤ exp(fUB24/2^24)`.
- `.dual vLo24 eNum eDen`: certifies `vLo24/2^24 ≤ π²/(c·e^d)`, `1 < eNum/eDen ≤ exp(vLo24/2^24)`, and
  `π · (1 + 2·E²/(E³ - 1))² ≤ c · exp(d + 2·fUB24/2^24)`. -/
def checkThetaEndNat (c dShift fUB24 : Nat) : ThetaEndCert → Bool
  | .direct uLo24 eNum eDen =>
      Nat.blt 0 c && Nat.blt 0 uLo24 && Nat.blt 0 eDen && Nat.blt eDen eNum &&
      cMulExpLowerCheck c dShift uLo24 16777216 &&
      expLowerCheckNat uLo24 16777216 eNum eDen &&
      let e3m1 := Nat.sub (Nat.pow eNum 3) (Nat.pow eDen 3)
      let numT := Nat.add e3m1 (Nat.mul 2 (Nat.mul (Nat.pow eNum 2) eDen))
      expLowerCheckNat fUB24 16777216 numT e3m1
  | .dual vLo24 eNum eDen =>
      Nat.blt 0 c && Nat.blt 0 vLo24 && Nat.blt 0 eDen && Nat.blt eDen eNum &&
      -- `vLo24 / 2^24 ≤ 9869604 / (1000000 * c * e^d)` ↔ `c * e^d ≤ (9869604 * 2^24) / (1000000 * vLo24)`
      cMulExpUpperCheck c dShift (Nat.mul 9869604 16777216) (Nat.mul 1000000 vLo24) &&
      expLowerCheckNat vLo24 16777216 eNum eDen &&
      -- `31415927/10000000 * (numT / e3m1)^2 ≤ c * exp((dShift + 2*fUB24 - CUT_SHIFT)/2^24)`
      let e3m1 := Nat.sub (Nat.pow eNum 3) (Nat.pow eDen 3)
      let numT := Nat.add e3m1 (Nat.mul 2 (Nat.mul (Nat.pow eNum 2) eDen))
      cMulExpLowerCheck c (Nat.add dShift (Nat.mul 2 fUB24))
        (Nat.mul 31415927 (Nat.pow numT 2)) (Nat.mul 10000000 (Nat.pow e3m1 2))

private lemma pi_sq_ge_rat : ((9869604 : ℝ) / 1000000) ≤ Real.pi ^ 2 := by
  have hpi : (31415926 / 10000000 : ℝ) ≤ Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  nlinarith

private lemma pi_le_rat : Real.pi ≤ ((31415927 : ℝ) / 10000000) := by
  have := Real.pi_lt_d20; norm_num at this ⊢; linarith

theorem checkThetaEndNat_sound {c dShift fUB24 : Nat} {cert : ThetaEndCert}
    (h : checkThetaEndNat c dShift fUB24 cert = true) :
    0 < c ∧
    Real.log (theta3 ((c : ℝ) * Real.exp (((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216))) ≤
      (fUB24 : ℝ) / 16777216 := by
  cases cert with
  | direct uLo24 eNum eDen =>
    unfold checkThetaEndNat at h
    simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_pow_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hc, huLo⟩, heDen⟩, heLt⟩, hcu⟩, heExp⟩, hfExp⟩
    have hcP : 0 < c := Nat.le_of_ble_eq_true hc
    have huP : 0 < uLo24 := Nat.le_of_ble_eq_true huLo
    have heDP : 0 < eDen := Nat.le_of_ble_eq_true heDen
    have heGt : eDen < eNum := Nat.le_of_ble_eq_true heLt
    refine ⟨hcP, ?_⟩
    have hcuR := (cMulExpLowerCheck_sound hcP hcu).2
    have heExpR := (expLowerCheckNat_sound heExp).2.2
    have hfExpR := (expLowerCheckNat_sound hfExp).2.2
    have huR_pos : (0 : ℝ) < (uLo24 : ℝ) / 16777216 := by positivity
    have hE1 : (1 : ℝ) < (eNum : ℝ) / (eDen : ℝ) := by
      rw [one_lt_div (Nat.cast_pos.mpr heDP)]; exact_mod_cast heGt
    have hth1 : theta3 ((c : ℝ) * Real.exp (((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216)) ≤
        theta3 ((uLo24 : ℝ) / 16777216) :=
      theta3_antitone huR_pos hcuR
    have hth2 := theta3_le_of_exp_lower huR_pos hE1 heExpR
    have he3_lt : eDen ^ 3 < eNum ^ 3 := Nat.pow_lt_pow_left heGt (by decide)
    have hfrac : (1 : ℝ) + 2 * ((eNum : ℝ) / (eDen : ℝ)) ^ 2 / (((eNum : ℝ) / (eDen : ℝ)) ^ 3 - 1) =
        (((eNum ^ 3 - eDen ^ 3) + 2 * (eNum ^ 2 * eDen) : Nat) : ℝ) /
          ((eNum ^ 3 - eDen ^ 3 : Nat) : ℝ) := by
      have hsubR : ((eNum ^ 3 - eDen ^ 3 : Nat) : ℝ) = (eNum : ℝ) ^ 3 - (eDen : ℝ) ^ 3 := by
        rw [Nat.cast_sub (le_of_lt he3_lt)]; push_cast; rfl
      have heDR : (0 : ℝ) < (eDen : ℝ) := Nat.cast_pos.mpr heDP
      have hdiff_pos : (0 : ℝ) < (eNum : ℝ) ^ 3 - (eDen : ℝ) ^ 3 := by
        have : (eDen : ℝ) ^ 3 < (eNum : ℝ) ^ 3 := by exact_mod_cast he3_lt
        linarith
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hsubR]
      push_cast
      field_simp [heDR.ne', hdiff_pos.ne']
    have hth_pos : 0 < theta3 ((c : ℝ) * Real.exp (((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216)) := by
      linarith [theta3_ge_one (by positivity : (0 : ℝ) < (c : ℝ) * Real.exp (((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216))]
    have hle : theta3 ((c : ℝ) * Real.exp (((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216)) ≤
        Real.exp ((fUB24 : ℝ) / 16777216) := by
      have h1 := hth1.trans hth2
      rw [hfrac] at h1
      exact h1.trans (by simpa using hfExpR)
    exact (Real.log_le_iff_le_exp hth_pos).mpr hle
  | dual vLo24 eNum eDen =>
    unfold checkThetaEndNat at h
    simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_pow_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hc, hvLo⟩, heDen⟩, heLt⟩, hcv⟩, heExp⟩, hfExp⟩
    have hcP : 0 < c := Nat.le_of_ble_eq_true hc
    have hvP : 0 < vLo24 := Nat.le_of_ble_eq_true hvLo
    have heDP : 0 < eDen := Nat.le_of_ble_eq_true heDen
    have heGt : eDen < eNum := Nat.le_of_ble_eq_true heLt
    refine ⟨hcP, ?_⟩
    set u : ℝ := (c : ℝ) * Real.exp (((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216)
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hcvR := (cMulExpUpperCheck_sound hcP hcv).2
    have hv_le_dual : (vLo24 : ℝ) / 16777216 ≤ Real.pi ^ 2 / u := by
      rw [le_div_iff₀ hu_pos]
      have h1 : (vLo24 : ℝ) / 16777216 * u ≤ (9869604 : ℝ) / 1000000 := by
        have hmul := mul_le_mul_of_nonneg_left hcvR (by positivity : (0 : ℝ) ≤ (vLo24 : ℝ) / 16777216)
        have hsimp : (vLo24 : ℝ) / 16777216 * (((9869604 * 16777216 : Nat) : ℝ) / ((1000000 * vLo24 : Nat) : ℝ)) =
            (9869604 : ℝ) / 1000000 := by
          have hvR : (0 : ℝ) < (vLo24 : ℝ) := Nat.cast_pos.mpr hvP
          rw [Nat.cast_mul, Nat.cast_mul]
          push_cast; field_simp [hvR.ne']
        linarith
      exact h1.trans pi_sq_ge_rat
    have heExpR := (expLowerCheckNat_sound heExp).2.2
    have hE1 : (1 : ℝ) < (eNum : ℝ) / (eDen : ℝ) := by
      rw [one_lt_div (Nat.cast_pos.mpr heDP)]; exact_mod_cast heGt
    have hE_dual : (eNum : ℝ) / (eDen : ℝ) ≤ Real.exp (Real.pi ^ 2 / u) :=
      heExpR.trans (Real.exp_le_exp.mpr hv_le_dual)
    have hth_dual := theta3_le_of_exp_lower (div_pos (sq_pos_of_pos Real.pi_pos) hu_pos) hE1 hE_dual
    have he3_lt : eDen ^ 3 < eNum ^ 3 := Nat.pow_lt_pow_left heGt (by decide)
    set T : ℝ := (((eNum ^ 3 - eDen ^ 3) + 2 * (eNum ^ 2 * eDen) : Nat) : ℝ) /
      ((eNum ^ 3 - eDen ^ 3 : Nat) : ℝ)
    have hT_eq : (1 : ℝ) + 2 * ((eNum : ℝ) / (eDen : ℝ)) ^ 2 / (((eNum : ℝ) / (eDen : ℝ)) ^ 3 - 1) = T := by
      dsimp only [T]
      have hsubR : ((eNum ^ 3 - eDen ^ 3 : Nat) : ℝ) = (eNum : ℝ) ^ 3 - (eDen : ℝ) ^ 3 := by
        rw [Nat.cast_sub (le_of_lt he3_lt)]; push_cast; rfl
      have heDR : (0 : ℝ) < (eDen : ℝ) := Nat.cast_pos.mpr heDP
      have hdiff_pos : (0 : ℝ) < (eNum : ℝ) ^ 3 - (eDen : ℝ) ^ 3 := by
        have : (eDen : ℝ) ^ 3 < (eNum : ℝ) ^ 3 := by exact_mod_cast he3_lt
        linarith
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hsubR]
      push_cast; field_simp [heDR.ne', hdiff_pos.ne']
    rw [hT_eq] at hth_dual
    have hfExpR := (cMulExpLowerCheck_sound hcP hfExp).2
    have hexp_split :
        (c : ℝ) * Real.exp ((((dShift + 2 * fUB24 : Nat) : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216) =
        u * (Real.exp ((fUB24 : ℝ) / 16777216)) ^ 2 := by
      dsimp only [u]
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      congr 2; push_cast; ring
    rw [hexp_split] at hfExpR
    have hT_sq : ((31415927 : ℝ) / 10000000) * T ^ 2 ≤ u * (Real.exp ((fUB24 : ℝ) / 16777216)) ^ 2 := by
      have heq : (((31415927 * ((eNum ^ 3 - eDen ^ 3) + 2 * (eNum ^ 2 * eDen)) ^ 2 : Nat) : ℝ) /
          ((10000000 * (eNum ^ 3 - eDen ^ 3) ^ 2 : Nat) : ℝ)) =
          ((31415927 : ℝ) / 10000000) * T ^ 2 := by
        dsimp only [T]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
        push_cast; ring
      rwa [heq] at hfExpR
    have hpi_T : (Real.pi / u) * T ^ 2 ≤ (Real.exp ((fUB24 : ℝ) / 16777216)) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hu_pos]
      have h1 : Real.pi * T ^ 2 ≤ ((31415927 : ℝ) / 10000000) * T ^ 2 :=
        mul_le_mul_of_nonneg_right pi_le_rat (sq_nonneg T)
      linarith
    have hth_sq : (theta3 u) ^ 2 ≤ (Real.exp ((fUB24 : ℝ) / 16777216)) ^ 2 := by
      rw [theta3_eq_dual hu_pos, mul_pow, Real.sq_sqrt (div_pos Real.pi_pos hu_pos).le]
      have hth_nn : 0 ≤ theta3 (Real.pi ^ 2 / u) := by
        linarith [theta3_ge_one (div_pos (sq_pos_of_pos Real.pi_pos) hu_pos)]
      have hsq_le : (theta3 (Real.pi ^ 2 / u)) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hth_nn hth_dual 2
      exact (mul_le_mul_of_nonneg_left hsq_le (div_pos Real.pi_pos hu_pos).le).trans hpi_T
    have hth_pos : 0 < theta3 u := by linarith [theta3_ge_one hu_pos]
    have hth_le : theta3 u ≤ Real.exp ((fUB24 : ℝ) / 16777216) := by
      nlinarith [Real.exp_pos ((fUB24 : ℝ) / 16777216)]
    exact (Real.log_le_iff_le_exp hth_pos).mpr hth_le

#print axioms convexOn_log_theta3_exp
#print axioms log_theta3_secant_le
#print axioms checkThetaEndNat_sound

/-! ## Section 4: Smooth Subgradient & Pure-`Nat` Derivative Certifiers for `Fenchel-ADR` -/

/-- Exact negative derivative `g(u) = -(d/du) log(θ_3(c · e^u)) ∈ [0, 1/2]`. -/
noncomputable def negLogThetaDeriv (c u : ℝ) : ℝ := -fGlobal1 (u + Real.log c)

private lemma fGlobal2_nonneg (d : ℝ) : 0 ≤ fGlobal2 d := by
  unfold fGlobal2
  split_ifs with h1
  · exact fR2_nonneg h1.le
  · exact fR2_nonneg (by linarith [two_log_pi_gt_two])

private lemma fGlobal1_mono : Monotone fGlobal1 :=
  monotone_of_deriv_nonneg (fun d => (hasDerivAt_fGlobal1_all d).differentiableAt)
    (fun d => by rw [(hasDerivAt_fGlobal1_all d).deriv]; exact fGlobal2_nonneg d)

theorem negLogThetaDeriv_antitone {c : ℝ} : Antitone (negLogThetaDeriv c) := by
  intro u v huv
  unfold negLogThetaDeriv
  exact neg_le_neg (fGlobal1_mono (by linarith))

private lemma fR1_nonpos {d : ℝ} (_hd : 1 ≤ d) : fR1 d ≤ 0 := by
  unfold fR1
  have hpos : 0 < 1 + 2 * hSum d := by linarith [hSum_nonneg d]
  refine div_nonpos_of_nonpos_of_nonneg ?_ hpos.le
  have hnn : 0 ≤ ∑' n, (-gTerm1 n d) := tsum_nonneg fun n => by
    unfold gTerm1 gTerm; rw [neg_mul, neg_neg]; positivity
  rw [tsum_neg] at hnn
  unfold hSum1; linarith

theorem negLogThetaDeriv_bounds {c : ℝ} (u : ℝ) :
    0 ≤ negLogThetaDeriv c u ∧ negLogThetaDeriv c u ≤ 1 / 2 := by
  set x := u + Real.log c
  have hhi : fGlobal1 x ≤ 0 := by
    have hm := fGlobal1_mono (le_max_left x 2)
    have hgt : (1 : ℝ) < max x 2 := lt_of_lt_of_le (by norm_num) (le_max_right x 2)
    have heq : fGlobal1 (max x 2) = fR1 (max x 2) := by unfold fGlobal1; rw [if_pos hgt]
    linarith [fR1_nonpos hgt.le]
  have hlo : (-1 / 2 : ℝ) ≤ fGlobal1 x := by
    have hm := fGlobal1_mono (min_le_left x 0)
    have hle0 : min x 0 ≤ 0 := min_le_right x 0
    have hnot : ¬((1 : ℝ) < min x 0) := by linarith
    have heq : fGlobal1 (min x 0) = -1 / 2 - fR1 (2 * Real.log Real.pi - min x 0) := by
      unfold fGlobal1; rw [if_neg hnot]
    have href : (1 : ℝ) ≤ 2 * Real.log Real.pi - min x 0 := by linarith [two_log_pi_gt_two]
    linarith [fR1_nonpos href]
  unfold negLogThetaDeriv; constructor <;> linarith

/-- **Exact Smooth Subgradient Inequality**: for any `c > 0` and `u, z ∈ ℝ`,
`log(θ_3(c · e^u)) ≤ log(θ_3(c · e^z)) + g(u) · (z - u)`. -/
theorem log_theta3_subgradient {c : ℝ} (hc : 0 < c) (u z : ℝ) :
    Real.log (theta3 (c * Real.exp u)) ≤
      Real.log (theta3 (c * Real.exp z)) + negLogThetaDeriv c u * (z - u) := by
  have hEq : ∀ t : ℝ, Real.log (theta3 (c * Real.exp t)) = fLogTheta (t + Real.log c) := fun t => by
    unfold fLogTheta; rw [Real.exp_add, Real.exp_log hc, mul_comm]
  rw [hEq u, hEq z]
  unfold negLogThetaDeriv
  set a := u + Real.log c
  set b := z + Real.log c
  have hba : z - u = b - a := by dsimp [a, b]; ring
  rw [hba]
  rcases lt_trichotomy a b with hab | hab | hba'
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope fLogTheta fGlobal1 hab
      (fun x _ => (hasDerivAt_fLogTheta_all x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_fLogTheta_all x)
    have hmono := fGlobal1_mono hξ.1.le
    have hdiff : 0 < b - a := sub_pos.mpr hab
    have heq := (eq_div_iff hdiff.ne').mp hslope
    nlinarith
  · rw [hab]; simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope fLogTheta fGlobal1 hba'
      (fun x _ => (hasDerivAt_fLogTheta_all x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_fLogTheta_all x)
    have hmono := fGlobal1_mono hξ.2.le
    have hdiff : 0 < a - b := sub_pos.mpr hba'
    have heq := (eq_div_iff hdiff.ne').mp hslope
    nlinarith

private lemma pi_sq_le_rat : Real.pi ^ 2 ≤ ((9869605 : ℝ) / 1000000) := by
  have hpi := pi_le_rat
  have hpi0 := Real.pi_pos
  nlinarith

private lemma exp_one_lt_272 : Real.exp 1 < ((272 : ℝ) / 100) := by
  have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith

private lemma nat_sq_add2_le_4_mul_pow3 : ∀ n : ℕ, (n + 2) ^ 2 ≤ 4 * 3 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_sq_add2_le_4_mul_pow3 n
    have h3 : (n + 3) ^ 2 ≤ 3 * (n + 2) ^ 2 := by
      have h1 : (n + 3) ^ 2 = n * n + 6 * n + 9 := by ring
      have h2 : 3 * (n + 2) ^ 2 = 3 * (n * n) + 12 * n + 12 := by ring
      omega
    calc (n + 1 + 2) ^ 2 = (n + 3) ^ 2 := by ring
      _ ≤ 3 * (n + 2) ^ 2 := h3
      _ ≤ 3 * (4 * 3 ^ n) := Nat.mul_le_mul_left 3 ih
      _ = 4 * 3 ^ (n + 1) := by rw [pow_succ]; ring

private lemma neg_fR1_ge {d E : ℝ} (hd : 1 ≤ d) (hE1 : 1 < E) (hE : E ≤ Real.exp (Real.exp d)) :
    2 * Real.exp d * Real.exp (-Real.exp d) / (1 + 2 * E ^ 2 / (E ^ 3 - 1)) ≤ -fR1 d := by
  set x := Real.exp d
  have hx_pos : 0 < x := Real.exp_pos d
  have hneg1 : x * Real.exp (-x) ≤ -hSum1 d := by
    have hsum_neg : Summable (fun n => -gTerm1 n d) := (summable_gTerm1 hd).neg
    have hsplit := hsum_neg.tsum_eq_zero_add
    have htail : 0 ≤ ∑' n : ℕ, -gTerm1 (n + 1) d := tsum_nonneg fun n => by
      unfold gTerm1 gTerm; rw [neg_mul, neg_neg]; positivity
    have h0 : -gTerm1 0 d = x * Real.exp (-x) := by
      unfold gTerm1 gTerm; dsimp [x]; simp
    have heq : -hSum1 d = ∑' n, (-gTerm1 n d) := by unfold hSum1; rw [tsum_neg]
    linarith
  have hden_pos : 0 < 1 + 2 * hSum d := by linarith [hSum_nonneg d]
  have hden_le : 1 + 2 * hSum d ≤ 1 + 2 * E ^ 2 / (E ^ 3 - 1) := by
    have hth : 1 + 2 * hSum d = theta3 x := (theta3_eq_one_add_two_pos hx_pos).symm
    rw [hth]
    exact theta3_le_of_exp_lower hx_pos hE1 hE
  have hE3 : 0 < E ^ 3 - 1 := by nlinarith [sq_nonneg (E - 1)]
  have hrhs_pos : 0 < 1 + 2 * E ^ 2 / (E ^ 3 - 1) := by positivity
  unfold fR1
  rw [← neg_div]
  calc 2 * x * Real.exp (-x) / (1 + 2 * E ^ 2 / (E ^ 3 - 1))
      ≤ (-(2 * hSum1 d)) / (1 + 2 * E ^ 2 / (E ^ 3 - 1)) :=
        div_le_div_of_nonneg_right (by linarith) hrhs_pos.le
    _ ≤ (-(2 * hSum1 d)) / (1 + 2 * hSum d) :=
        div_le_div_of_nonneg_left (by linarith [mul_pos hx_pos (Real.exp_pos (-x))]) hden_pos hden_le

private lemma neg_fR1_le {d : ℝ} (hd : 1 ≤ d) :
    -fR1 d ≤ 2 * Real.exp d * (Real.exp (-Real.exp d) + 5 * Real.exp (-4 * Real.exp d)) /
      (1 + 2 * Real.exp (-Real.exp d)) := by
  set x := Real.exp d
  have hx_pos : 0 < x := Real.exp_pos d
  have hx2 : (2 : ℝ) ≤ x := two_le_exp_one.trans (Real.exp_le_exp.mpr hd)
  have hden_ge : 1 + 2 * Real.exp (-x) ≤ 1 + 2 * hSum d := by
    have hsplit := (summable_gTerm hd).tsum_eq_zero_add
    have htail : 0 ≤ ∑' n : ℕ, gTerm (n + 1) d := tsum_nonneg fun _ => (Real.exp_pos _).le
    have h0 : gTerm 0 d = Real.exp (-x) := by unfold gTerm; dsimp [x]; simp
    unfold hSum; linarith
  have hnum_le : -hSum1 d ≤ x * (Real.exp (-x) + 5 * Real.exp (-4 * x)) := by
    have hsum_neg : Summable (fun n => -gTerm1 n d) := (summable_gTerm1 hd).neg
    have hsplit := hsum_neg.tsum_eq_zero_add
    have h0 : -gTerm1 0 d = x * Real.exp (-x) := by
      unfold gTerm1 gTerm; dsimp [x]; simp
    have h4x_ge : (16 : ℝ) ≤ Real.exp (4 * x) := by
      have h1 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) two_le_exp_one 4
      have h2 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 4 ≤ Real.exp (4 * x) := Real.exp_le_exp.mpr (by linarith)
      norm_num at h1; linarith
    have he4_le : Real.exp (-4 * x) ≤ (1 : ℝ) / 16 := by
      rw [show -4 * x = -(4 * x) by ring, Real.exp_neg, inv_eq_one_div,
          div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith
    set q : ℝ := 3 * Real.exp (-4 * x)
    have hq_nn : 0 ≤ q := by dsimp [q]; positivity
    have hq_le : q ≤ (3 : ℝ) / 16 := by dsimp [q]; linarith
    have hq_lt1 : q < 1 := by linarith
    have hgeom : Summable (fun n : ℕ => (4 * x * Real.exp (-4 * x)) * q ^ n) :=
      (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left _
    have htail_le : ∑' n : ℕ, -gTerm1 (n + 1) d ≤
        ∑' n : ℕ, (4 * x * Real.exp (-4 * x)) * q ^ n := by
      refine (hsum_neg.comp_injective Nat.succ_injective).tsum_le_tsum (fun n => ?_) hgeom
      unfold gTerm1 gTerm
      rw [neg_mul, neg_neg]
      have hnat_sq : ((n + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (3 : ℝ) ^ n := by
        exact_mod_cast nat_sq_add2_le_4_mul_pow3 n
      have hnat_lin : (4 : ℝ) + 4 * (n : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      have hexp_le : Real.exp (-x * ((n + 1 + 1 : ℕ) : ℝ) ^ 2) ≤
          Real.exp (-4 * x) * (Real.exp (-4 * x)) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      have hmul1 : ((n + 1 + 1 : ℕ) : ℝ) ^ 2 * x * Real.exp (-x * ((n + 1 + 1 : ℕ) : ℝ) ^ 2) ≤
          (4 * (3 : ℝ) ^ n) * x * (Real.exp (-4 * x) * (Real.exp (-4 * x)) ^ n) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hnat_sq hx_pos.le) hexp_le
          (Real.exp_pos _).le (by positivity)
      have hrhs_eq : (4 * (3 : ℝ) ^ n) * x * (Real.exp (-4 * x) * (Real.exp (-4 * x)) ^ n) =
          (4 * x * Real.exp (-4 * x)) * q ^ n := by
        dsimp [q]; rw [mul_pow]; ring
      dsimp [x] at hmul1 hrhs_eq ⊢
      linarith
    have hgeom_val : ∑' n : ℕ, (4 * x * Real.exp (-4 * x)) * q ^ n ≤ 5 * x * Real.exp (-4 * x) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]
      have h1mq : (13 : ℝ) / 16 ≤ 1 - q := by linarith
      have hinv : (1 - q)⁻¹ ≤ (5 : ℝ) / 4 := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - q)]; linarith
      have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 4 * x * Real.exp (-4 * x))
      linarith
    have heq : -hSum1 d = ∑' n, (-gTerm1 n d) := by unfold hSum1; rw [tsum_neg]
    linarith
  have hden_pos1 : 0 < 1 + 2 * Real.exp (-x) := by positivity
  have hnum_nn : 0 ≤ -(2 * hSum1 d) := by
    have := fR1_nonpos hd
    unfold fR1 at this
    have hp : 0 < 1 + 2 * hSum d := by linarith [hSum_nonneg d]
    have h1 := (div_nonpos_iff.mp this)
    rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  unfold fR1
  rw [← neg_div]
  calc (-(2 * hSum1 d)) / (1 + 2 * hSum d)
      ≤ (-(2 * hSum1 d)) / (1 + 2 * Real.exp (-x)) :=
        div_le_div_of_nonneg_left hnum_nn hden_pos1 hden_ge
    _ ≤ (2 * x * (Real.exp (-x) + 5 * Real.exp (-4 * x))) / (1 + 2 * Real.exp (-x)) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos1.le

/-- Pure-`Nat` check: `target24 / 2^24 ≤ 2 * (xLo24/2^24) / E_hi / (1 + 2 * E_lo^2 / (E_lo^3 - 1))`. -/
def checkRGeNat (xLo24 eLoNum eLoDen eHiNum eHiDen target24 : Nat) : Bool :=
  Nat.blt 0 eLoDen && Nat.blt eLoDen eLoNum && Nat.blt 0 eHiDen && Nat.blt 0 eHiNum &&
  let e3m1 := Nat.sub (Nat.pow eLoNum 3) (Nat.pow eLoDen 3)
  let numT := Nat.add e3m1 (Nat.mul 2 (Nat.mul (Nat.pow eLoNum 2) eLoDen))
  Nat.ble (Nat.mul (Nat.mul target24 numT) eHiNum) (Nat.mul (Nat.mul (Nat.mul 2 xLo24) e3m1) eHiDen)

/-- Pure-`Nat` check: `2 * (xHi24/2^24) * (E_lo^{-1} + 5*E_lo^{-4}) / (1 + 2*E_hi^{-1}) ≤ target24 / 2^24`. -/
def checkRLeNat (xHi24 eLoNum eLoDen eHiNum eHiDen target24 : Nat) : Bool :=
  Nat.blt 0 eLoDen && Nat.blt 0 eLoNum && Nat.blt 0 eHiDen && Nat.blt 0 eHiNum &&
  let eLo3 := Nat.pow eLoNum 3
  let eLo4 := Nat.mul eLo3 eLoNum
  let numR := Nat.add (Nat.mul eLoDen eLo3) (Nat.mul 5 (Nat.pow eLoDen 4))
  let denH := Nat.add eHiNum (Nat.mul 2 eHiDen)
  Nat.ble (Nat.mul (Nat.mul (Nat.mul 2 xHi24) numR) eHiNum) (Nat.mul (Nat.mul target24 eLo4) denH)

private lemma checkRGeNat_spec {d : ℝ} {xLo24 eLoNum eLoDen eHiNum eHiDen target24 : Nat}
    (hd : 1 ≤ d)
    (hxLo : (xLo24 : ℝ) / 16777216 ≤ Real.exp d)
    (heLo : (eLoNum : ℝ) / (eLoDen : ℝ) ≤ Real.exp (Real.exp d))
    (heHi : Real.exp (Real.exp d) ≤ (eHiNum : ℝ) / (eHiDen : ℝ))
    (hchk : checkRGeNat xLo24 eLoNum eLoDen eHiNum eHiDen target24 = true) :
    (target24 : ℝ) / 16777216 ≤ -fR1 d := by
  unfold checkRGeNat at hchk
  simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_pow_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heLoD_b, heLoLt_b⟩, heHiD_b⟩, heHiN_b⟩, hle_b⟩
  have heLoD : 0 < eLoDen := Nat.le_of_ble_eq_true heLoD_b
  have heLoLt : eLoDen < eLoNum := Nat.le_of_ble_eq_true heLoLt_b
  have heHiD : 0 < eHiDen := Nat.le_of_ble_eq_true heHiD_b
  have heHiN : 0 < eHiNum := Nat.le_of_ble_eq_true heHiN_b
  have hE1 : (1 : ℝ) < (eLoNum : ℝ) / (eLoDen : ℝ) := by
    rw [one_lt_div (Nat.cast_pos.mpr heLoD)]; exact_mod_cast heLoLt
  have hbase := neg_fR1_ge hd hE1 heLo
  have he3_lt : eLoDen ^ 3 < eLoNum ^ 3 := Nat.pow_lt_pow_left heLoLt (by decide)
  have hfrac : (1 : ℝ) + 2 * ((eLoNum : ℝ) / (eLoDen : ℝ)) ^ 2 / (((eLoNum : ℝ) / (eLoDen : ℝ)) ^ 3 - 1) =
      (((eLoNum ^ 3 - eLoDen ^ 3) + 2 * (eLoNum ^ 2 * eLoDen) : Nat) : ℝ) /
        ((eLoNum ^ 3 - eLoDen ^ 3 : Nat) : ℝ) := by
    have hsubR : ((eLoNum ^ 3 - eLoDen ^ 3 : Nat) : ℝ) = (eLoNum : ℝ) ^ 3 - (eLoDen : ℝ) ^ 3 := by
      rw [Nat.cast_sub (le_of_lt he3_lt)]; push_cast; rfl
    have heDR : (0 : ℝ) < (eLoDen : ℝ) := Nat.cast_pos.mpr heLoD
    have hdiff_pos : (0 : ℝ) < (eLoNum : ℝ) ^ 3 - (eLoDen : ℝ) ^ 3 := by
      have : (eLoDen : ℝ) ^ 3 < (eLoNum : ℝ) ^ 3 := by exact_mod_cast he3_lt
      linarith
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hsubR]
    push_cast; field_simp [heDR.ne', hdiff_pos.ne']
  rw [hfrac] at hbase
  have hexp_inv : (eHiDen : ℝ) / (eHiNum : ℝ) ≤ Real.exp (-Real.exp d) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Nat.cast_pos.mpr heHiN) (Real.exp_pos _)]
    have h1 := (le_div_iff₀ (Nat.cast_pos.mpr heHiD)).mp heHi
    linarith
  have hnum_ge : 2 * ((xLo24 : ℝ) / 16777216) * ((eHiDen : ℝ) / (eHiNum : ℝ)) ≤
      2 * Real.exp d * Real.exp (-Real.exp d) := by
    have h1 : 2 * ((xLo24 : ℝ) / 16777216) ≤ 2 * Real.exp d := by linarith
    exact mul_le_mul h1 hexp_inv (by positivity) (by positivity)
  set e3m1N := eLoNum ^ 3 - eLoDen ^ 3
  set numTN := e3m1N + 2 * (eLoNum ^ 2 * eLoDen)
  have he3m1_pos : (0 : ℝ) < (e3m1N : ℝ) := by exact_mod_cast (show 0 < e3m1N by omega)
  have hnumT_pos : (0 : ℝ) < (numTN : ℝ) := by exact_mod_cast (show 0 < numTN by omega)
  have hleR : (target24 : ℝ) * (numTN : ℝ) * (eHiNum : ℝ) ≤
      2 * (xLo24 : ℝ) * (e3m1N : ℝ) * (eHiDen : ℝ) := by
    exact_mod_cast Nat.le_of_ble_eq_true hle_b
  have hstep1 : (target24 : ℝ) / 16777216 ≤
      2 * ((xLo24 : ℝ) / 16777216) * ((eHiDen : ℝ) / (eHiNum : ℝ)) / ((numTN : ℝ) / (e3m1N : ℝ)) := by
    rw [le_div_iff₀ (div_pos hnumT_pos he3m1_pos)]
    have heHiN_pos : (0 : ℝ) < (eHiNum : ℝ) := Nat.cast_pos.mpr heHiN
    rw [show (target24 : ℝ) / 16777216 * ((numTN : ℝ) / (e3m1N : ℝ)) =
        ((target24 : ℝ) * (numTN : ℝ) * (eHiNum : ℝ)) / (16777216 * (e3m1N : ℝ) * (eHiNum : ℝ)) by
          field_simp [he3m1_pos.ne', heHiN_pos.ne']]
    rw [show 2 * ((xLo24 : ℝ) / 16777216) * ((eHiDen : ℝ) / (eHiNum : ℝ)) =
        (2 * (xLo24 : ℝ) * (e3m1N : ℝ) * (eHiDen : ℝ)) / (16777216 * (e3m1N : ℝ) * (eHiNum : ℝ)) by
          field_simp [he3m1_pos.ne', heHiN_pos.ne']]
    exact div_le_div_of_nonneg_right hleR (by positivity)
  exact hstep1.trans ((div_le_div_of_nonneg_right hnum_ge (div_pos hnumT_pos he3m1_pos).le).trans hbase)

private lemma checkRLeNat_spec {d : ℝ} {xHi24 eLoNum eLoDen eHiNum eHiDen target24 : Nat}
    (hd : 1 ≤ d)
    (hxHi : Real.exp d ≤ (xHi24 : ℝ) / 16777216)
    (heLo : (eLoNum : ℝ) / (eLoDen : ℝ) ≤ Real.exp (Real.exp d))
    (heHi : Real.exp (Real.exp d) ≤ (eHiNum : ℝ) / (eHiDen : ℝ))
    (hchk : checkRLeNat xHi24 eLoNum eLoDen eHiNum eHiDen target24 = true) :
    -fR1 d ≤ (target24 : ℝ) / 16777216 := by
  unfold checkRLeNat at hchk
  simp only [Bool.and_eq_true, nat_add_eq, nat_mul_eq, nat_pow_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨heLoD_b, heLoN_b⟩, heHiD_b⟩, heHiN_b⟩, hle_b⟩
  have heLoD : 0 < eLoDen := Nat.le_of_ble_eq_true heLoD_b
  have heLoN : 0 < eLoNum := Nat.le_of_ble_eq_true heLoN_b
  have heHiD : 0 < eHiDen := Nat.le_of_ble_eq_true heHiD_b
  have heHiN : 0 < eHiNum := Nat.le_of_ble_eq_true heHiN_b
  have hbase := neg_fR1_le hd
  have hexp_le : Real.exp (-Real.exp d) ≤ (eLoDen : ℝ) / (eLoNum : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (Nat.cast_pos.mpr heLoN)]
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr heLoD)).mp heLo
    linarith
  have hexp4_le : Real.exp (-4 * Real.exp d) ≤ ((eLoDen : ℝ) / (eLoNum : ℝ)) ^ 4 := by
    have h4 : Real.exp (-4 * Real.exp d) = (Real.exp (-Real.exp d)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h4]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 4
  have hexp_ge : (eHiDen : ℝ) / (eHiNum : ℝ) ≤ Real.exp (-Real.exp d) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Nat.cast_pos.mpr heHiN) (Real.exp_pos _)]
    have h1 := (le_div_iff₀ (Nat.cast_pos.mpr heHiD)).mp heHi
    linarith
  have hnum_le : 2 * Real.exp d * (Real.exp (-Real.exp d) + 5 * Real.exp (-4 * Real.exp d)) ≤
      2 * ((xHi24 : ℝ) / 16777216) * ((eLoDen : ℝ) / (eLoNum : ℝ) + 5 * ((eLoDen : ℝ) / (eLoNum : ℝ)) ^ 4) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hden_ge : 1 + 2 * ((eHiDen : ℝ) / (eHiNum : ℝ)) ≤ 1 + 2 * Real.exp (-Real.exp d) := by linarith
  have hden_pos : (0 : ℝ) < 1 + 2 * ((eHiDen : ℝ) / (eHiNum : ℝ)) := by positivity
  have hstep1 : -fR1 d ≤
      2 * ((xHi24 : ℝ) / 16777216) * ((eLoDen : ℝ) / (eLoNum : ℝ) + 5 * ((eLoDen : ℝ) / (eLoNum : ℝ)) ^ 4) /
        (1 + 2 * ((eHiDen : ℝ) / (eHiNum : ℝ))) :=
    hbase.trans ((div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge).trans
      (div_le_div_of_nonneg_right hnum_le hden_pos.le))
  have hleR : 2 * (xHi24 : ℝ) * ((eLoDen : ℝ) * (eLoNum : ℝ) ^ 3 + 5 * (eLoDen : ℝ) ^ 4) * (eHiNum : ℝ) ≤
      (target24 : ℝ) * ((eLoNum : ℝ) ^ 3 * (eLoNum : ℝ)) * ((eHiNum : ℝ) + 2 * (eHiDen : ℝ)) := by
    exact_mod_cast Nat.le_of_ble_eq_true hle_b
  have heLoN_pos : (0 : ℝ) < (eLoNum : ℝ) := Nat.cast_pos.mpr heLoN
  have heHiN_pos : (0 : ℝ) < (eHiNum : ℝ) := Nat.cast_pos.mpr heHiN
  have hdenH_pos : (0 : ℝ) < (eHiNum : ℝ) + 2 * (eHiDen : ℝ) := by positivity
  have hstep2 :
      2 * ((xHi24 : ℝ) / 16777216) * ((eLoDen : ℝ) / (eLoNum : ℝ) + 5 * ((eLoDen : ℝ) / (eLoNum : ℝ)) ^ 4) /
        (1 + 2 * ((eHiDen : ℝ) / (eHiNum : ℝ))) ≤ (target24 : ℝ) / 16777216 := by
    rw [show 2 * ((xHi24 : ℝ) / 16777216) * ((eLoDen : ℝ) / (eLoNum : ℝ) + 5 * ((eLoDen : ℝ) / (eLoNum : ℝ)) ^ 4) /
        (1 + 2 * ((eHiDen : ℝ) / (eHiNum : ℝ))) =
        (2 * (xHi24 : ℝ) * ((eLoDen : ℝ) * (eLoNum : ℝ) ^ 3 + 5 * (eLoDen : ℝ) ^ 4) * (eHiNum : ℝ)) /
          (16777216 * ((eLoNum : ℝ) ^ 3 * (eLoNum : ℝ)) * ((eHiNum : ℝ) + 2 * (eHiDen : ℝ))) by
          field_simp [heLoN_pos.ne', heHiN_pos.ne', hdenH_pos.ne']]
    rw [div_le_iff₀ (by positivity)]
    have hrhs : (target24 : ℝ) / 16777216 * (16777216 * ((eLoNum : ℝ) ^ 3 * (eLoNum : ℝ)) * ((eHiNum : ℝ) + 2 * (eHiDen : ℝ))) =
        (target24 : ℝ) * ((eLoNum : ℝ) ^ 3 * (eLoNum : ℝ)) * ((eHiNum : ℝ) + 2 * (eHiDen : ℝ)) := by ring
    linarith
  exact hstep1.trans hstep2

/-- Certificate witnessing `a24 / 2^24 ≤ negLogThetaDeriv c d`. -/
inductive ThetaDerivLoCert where
  | zero
  | dualTail
  | direct (xLo24 xHi24 eLoNum eLoDen eHiNum eHiDen : Nat)
  | dual (yLo24 yHi24 eLoNum eLoDen eHiNum eHiDen : Nat)

/-- Certificate witnessing `negLogThetaDeriv c d ≤ b24 / 2^24`. -/
inductive ThetaDerivHiCert where
  | half
  | directTail
  | direct (xLo24 xHi24 eLoNum eLoDen eHiNum eHiDen : Nat)
  | dual (yLo24 yHi24 eLoNum eLoDen eHiNum eHiDen : Nat)

def checkThetaDerivLoNat (c dShift a24 : Nat) : ThetaDerivLoCert → Bool
  | .zero => Nat.blt 0 c && Nat.beq a24 0
  | .dualTail =>
      Nat.blt 0 c && Nat.ble a24 8388607 &&
      cMulExpUpperCheck c dShift 9869604 25000000
  | .direct xLo24 xHi24 eLoNum eLoDen eHiNum eHiDen =>
      Nat.blt 0 c && Nat.ble (Nat.mul 272 16777216) (Nat.mul 100 xLo24) &&
      cMulExpLowerCheck c dShift xLo24 16777216 &&
      cMulExpUpperCheck c dShift xHi24 16777216 &&
      expLowerCheckNat xLo24 16777216 eLoNum eLoDen &&
      expMulCheckNat eHiDen xHi24 16777216 eHiNum 1 &&
      checkRGeNat xLo24 eLoNum eLoDen eHiNum eHiDen a24
  | .dual yLo24 yHi24 eLoNum eLoDen eHiNum eHiDen =>
      Nat.blt 0 c && Nat.ble a24 8388608 &&
      Nat.ble (Nat.mul 272 16777216) (Nat.mul 100 yLo24) &&
      Nat.blt 0 yLo24 && Nat.blt 0 yHi24 &&
      cMulExpUpperCheck c dShift (Nat.mul 9869604 16777216) (Nat.mul 1000000 yLo24) &&
      cMulExpLowerCheck c dShift (Nat.mul 9869605 16777216) (Nat.mul 1000000 yHi24) &&
      expLowerCheckNat yLo24 16777216 eLoNum eLoDen &&
      expMulCheckNat eHiDen yHi24 16777216 eHiNum 1 &&
      checkRLeNat yHi24 eLoNum eLoDen eHiNum eHiDen (Nat.sub 8388608 a24)

def checkThetaDerivHiNat (c dShift b24 : Nat) : ThetaDerivHiCert → Bool
  | .half => Nat.blt 0 c && Nat.ble 8388608 b24
  | .directTail =>
      Nat.blt 0 c && Nat.ble 1 b24 &&
      cMulExpLowerCheck c dShift 25 1
  | .direct xLo24 xHi24 eLoNum eLoDen eHiNum eHiDen =>
      Nat.blt 0 c && Nat.ble (Nat.mul 272 16777216) (Nat.mul 100 xLo24) &&
      cMulExpLowerCheck c dShift xLo24 16777216 &&
      cMulExpUpperCheck c dShift xHi24 16777216 &&
      expLowerCheckNat xLo24 16777216 eLoNum eLoDen &&
      expMulCheckNat eHiDen xHi24 16777216 eHiNum 1 &&
      checkRLeNat xHi24 eLoNum eLoDen eHiNum eHiDen b24
  | .dual yLo24 yHi24 eLoNum eLoDen eHiNum eHiDen =>
      Nat.blt 0 c && Nat.ble b24 8388608 &&
      Nat.ble (Nat.mul 272 16777216) (Nat.mul 100 yLo24) &&
      Nat.blt 0 yLo24 && Nat.blt 0 yHi24 &&
      cMulExpUpperCheck c dShift (Nat.mul 9869604 16777216) (Nat.mul 1000000 yLo24) &&
      cMulExpLowerCheck c dShift (Nat.mul 9869605 16777216) (Nat.mul 1000000 yHi24) &&
      expLowerCheckNat yLo24 16777216 eLoNum eLoDen &&
      expMulCheckNat eHiDen yHi24 16777216 eHiNum 1 &&
      checkRGeNat yLo24 eLoNum eLoDen eHiNum eHiDen (Nat.sub 8388608 b24)

private lemma neg_fR1_log25_le : -fR1 (Real.log 25) ≤ (1 : ℝ) / 16777216 := by
  have hd1 : (1 : ℝ) < Real.log 25 :=
    Real.exp_lt_exp.mp (by rw [Real.exp_log (by norm_num : (0 : ℝ) < 25)]; linarith [exp_one_lt_272])
  have hbase := neg_fR1_le hd1.le
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 25)] at hbase
  have he25 : (70000000000 : ℝ) ≤ Real.exp 25 := by
    have h1 : ((2718281828 : ℝ) / 1000000000) ^ 25 ≤ (Real.exp 1) ^ 25 :=
      pow_le_pow_left₀ (by norm_num) e_lower_rat 25
    rw [← Real.exp_nat_mul] at h1
    have hnum : (70000000000 : ℝ) ≤ ((2718281828 : ℝ) / 1000000000) ^ 25 := by
      have h5 : (14841 / 100 : ℝ) ≤ ((2718281828 : ℝ) / 1000000000) ^ 5 := by norm_num
      have h25' := pow_le_pow_left₀ (by norm_num) h5 5
      rw [← pow_mul] at h25'
      exact (by norm_num : (70000000000 : ℝ) ≤ (14841 / 100 : ℝ) ^ 5).trans h25'
    simpa using hnum.trans h1
  have hexp_m25 : Real.exp (-25 : ℝ) ≤ (1 : ℝ) / 70000000000 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hexp_m100 : Real.exp (-4 * (25 : ℝ)) ≤ Real.exp (-25 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
  have hden : (1 : ℝ) ≤ 1 + 2 * Real.exp (-25 : ℝ) := by linarith [Real.exp_pos (-25 : ℝ)]
  have hnum_nn : 0 ≤ 2 * (25 : ℝ) * (Real.exp (-25 : ℝ) + 5 * Real.exp (-4 * (25 : ℝ))) := by positivity
  calc -fR1 (Real.log 25)
      ≤ 2 * (25 : ℝ) * (Real.exp (-25 : ℝ) + 5 * Real.exp (-4 * (25 : ℝ))) / (1 + 2 * Real.exp (-25 : ℝ)) := hbase
    _ ≤ 2 * (25 : ℝ) * (Real.exp (-25 : ℝ) + 5 * Real.exp (-4 * (25 : ℝ))) := div_le_self hnum_nn hden
    _ ≤ 300 * Real.exp (-25 : ℝ) := by linarith
    _ ≤ 300 * ((1 : ℝ) / 70000000000) := by linarith
    _ ≤ (1 : ℝ) / 16777216 := by norm_num

private lemma deriv_dual_prep {c dShift yLo24 yHi24 eLoNum eLoDen eHiNum eHiDen : Nat}
    (hc : 0 < c) (hyLoP : 0 < yLo24) (hyHiP : 0 < yHi24) (heHiDP : 0 < eHiDen)
    (h272 : 272 * 16777216 ≤ 100 * yLo24)
    (hlo : cMulExpUpperCheck c dShift (Nat.mul 9869604 16777216) (Nat.mul 1000000 yLo24) = true)
    (hhi : cMulExpLowerCheck c dShift (Nat.mul 9869605 16777216) (Nat.mul 1000000 yHi24) = true)
    (heLo : expLowerCheckNat yLo24 16777216 eLoNum eLoDen = true)
    (heHi : expMulCheckNat eHiDen yHi24 16777216 eHiNum 1 = true) :
    let u := ((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216
    let d := 2 * Real.log Real.pi - (u + Real.log (c : ℝ))
    1 < d ∧ negLogThetaDeriv (c : ℝ) u = 1 / 2 + fR1 d ∧
      (yLo24 : ℝ) / 16777216 ≤ Real.exp d ∧ Real.exp d ≤ (yHi24 : ℝ) / 16777216 ∧
      (eLoNum : ℝ) / (eLoDen : ℝ) ≤ Real.exp (Real.exp d) ∧
      Real.exp (Real.exp d) ≤ (eHiNum : ℝ) / (eHiDen : ℝ) := by
  intro u d
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  set x : ℝ := (c : ℝ) * Real.exp u
  have hx_pos : 0 < x := mul_pos hcR (Real.exp_pos u)
  have hexp_d : Real.exp d = Real.pi ^ 2 / x := by
    dsimp [d, x]
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hcR, mul_comm (2 : ℝ), Real.exp_mul,
        Real.exp_log Real.pi_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm (Real.exp u)]
  have hyLo : (yLo24 : ℝ) / 16777216 ≤ Real.exp d := by
    rw [hexp_d, le_div_iff₀ hx_pos]
    have hcv := (cMulExpUpperCheck_sound hc hlo).2
    have h1 : (yLo24 : ℝ) / 16777216 * x ≤ (9869604 : ℝ) / 1000000 := by
      have hmul := mul_le_mul_of_nonneg_left hcv (by positivity : (0 : ℝ) ≤ (yLo24 : ℝ) / 16777216)
      have hsimp : (yLo24 : ℝ) / 16777216 * (((Nat.mul 9869604 16777216 : Nat) : ℝ) / ((Nat.mul 1000000 yLo24 : Nat) : ℝ)) =
          (9869604 : ℝ) / 1000000 := by
        have hvR : (0 : ℝ) < (yLo24 : ℝ) := Nat.cast_pos.mpr hyLoP
        simp only [nat_mul_eq, Nat.cast_mul]; push_cast; field_simp [hvR.ne']
      linarith
    exact h1.trans pi_sq_ge_rat
  have hyHi : Real.exp d ≤ (yHi24 : ℝ) / 16777216 := by
    rw [hexp_d, div_le_iff₀ hx_pos]
    have hcv := (cMulExpLowerCheck_sound hc hhi).2
    have h1 : (9869605 : ℝ) / 1000000 ≤ (yHi24 : ℝ) / 16777216 * x := by
      have hmul := mul_le_mul_of_nonneg_left hcv (by positivity : (0 : ℝ) ≤ (yHi24 : ℝ) / 16777216)
      have hsimp : (yHi24 : ℝ) / 16777216 * (((Nat.mul 9869605 16777216 : Nat) : ℝ) / ((Nat.mul 1000000 yHi24 : Nat) : ℝ)) =
          (9869605 : ℝ) / 1000000 := by
        have hvR : (0 : ℝ) < (yHi24 : ℝ) := Nat.cast_pos.mpr hyHiP
        simp only [nat_mul_eq, Nat.cast_mul]; push_cast; field_simp [hvR.ne']
      linarith
    exact pi_sq_le_rat.trans h1
  have h272R : (272 : ℝ) / 100 ≤ (yLo24 : ℝ) / 16777216 := by
    have : (272 : ℝ) * 16777216 ≤ 100 * (yLo24 : ℝ) := by exact_mod_cast h272
    linarith
  have hd1 : 1 < d := Real.exp_lt_exp.mp (lt_of_lt_of_le exp_one_lt_272 (h272R.trans hyLo))
  have hderiv : negLogThetaDeriv (c : ℝ) u = 1 / 2 + fR1 d := by
    unfold negLogThetaDeriv
    have hlt : u + Real.log (c : ℝ) < 2 * Real.log Real.pi - 1 := by dsimp [d] at hd1; linarith
    rw [fGlobal1_eq_left hlt]; dsimp [d]; ring
  have hELo := (expLowerCheckNat_sound heLo).2.2.trans (Real.exp_le_exp.mpr hyLo)
  have hEHi : Real.exp (Real.exp d) ≤ (eHiNum : ℝ) / (eHiDen : ℝ) := by
    have h1 := (expMulCheckNat_sound heHi).2.2
    rw [Nat.cast_one, div_one] at h1
    exact (Real.exp_le_exp.mpr hyHi).trans ((le_div_iff₀ (Nat.cast_pos.mpr heHiDP)).mpr (by linarith))
  exact ⟨hd1, hderiv, hyLo, hyHi, hELo, hEHi⟩

theorem checkThetaDerivLoNat_sound {c dShift a24 : Nat} {cert : ThetaDerivLoCert}
    (h : checkThetaDerivLoNat c dShift a24 cert = true) :
    0 < c ∧ (a24 : ℝ) / 16777216 ≤ negLogThetaDeriv (c : ℝ) (((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216) := by
  cases cert with
  | zero =>
    unfold checkThetaDerivLoNat at h; simp only [Bool.and_eq_true] at h
    have hc : 0 < c := Nat.le_of_ble_eq_true h.1
    have ha : a24 = 0 := Nat.eq_of_beq_eq_true h.2
    subst ha
    exact ⟨hc, by simp [(negLogThetaDeriv_bounds _).1]⟩
  | dualTail =>
    unfold checkThetaDerivLoNat at h; simp only [Bool.and_eq_true] at h
    have hc : 0 < c := Nat.le_of_ble_eq_true h.1.1
    have ha : (a24 : ℝ) ≤ 8388607 := by exact_mod_cast Nat.le_of_ble_eq_true h.1.2
    have hcv := (cMulExpUpperCheck_sound hc h.2).2
    have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    set u := ((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216
    set d := 2 * Real.log Real.pi - (u + Real.log (c : ℝ))
    have hexp_d : Real.exp d = Real.pi ^ 2 / ((c : ℝ) * Real.exp u) := by
      dsimp [d]
      rw [Real.exp_sub, Real.exp_add, Real.exp_log hcR, mul_comm (2 : ℝ), Real.exp_mul,
          Real.exp_log Real.pi_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm (Real.exp u)]
    have h25_le : (25 : ℝ) ≤ Real.exp d := by
      rw [hexp_d, le_div_iff₀ (mul_pos hcR (Real.exp_pos u))]
      have h1 : (25 : ℝ) * ((c : ℝ) * Real.exp u) ≤ (9869604 : ℝ) / 1000000 := by
        have : (25 : ℝ) * ((9869604 : ℝ) / 25000000) = (9869604 : ℝ) / 1000000 := by norm_num
        linarith
      exact h1.trans pi_sq_ge_rat
    have hd_ge : Real.log 25 ≤ d := Real.exp_le_exp.mp (by rwa [Real.exp_log (by norm_num : (0 : ℝ) < 25)])
    have hd1 : (1 : ℝ) < Real.log 25 :=
      Real.exp_lt_exp.mp (by rw [Real.exp_log (by norm_num : (0 : ℝ) < 25)]; linarith [exp_one_lt_272])
    have hlt : u + Real.log (c : ℝ) < 2 * Real.log Real.pi - 1 := by dsimp [d] at hd_ge; linarith
    have hderiv : negLogThetaDeriv (c : ℝ) u = 1 / 2 + fR1 d := by
      unfold negLogThetaDeriv; rw [fGlobal1_eq_left hlt]; dsimp [d]; ring
    have hmono : fR1 (Real.log 25) ≤ fR1 d := by
      have hm := fGlobal1_mono hd_ge
      unfold fGlobal1 at hm
      rw [if_pos hd1, if_pos (lt_of_lt_of_le hd1 hd_ge)] at hm; exact hm
    refine ⟨hc, ?_⟩
    rw [hderiv]
    linarith [neg_fR1_log25_le]
  | direct xLo24 xHi24 eLoNum eLoDen eHiNum eHiDen =>
    unfold checkThetaDerivLoNat at h; simp only [Bool.and_eq_true, nat_mul_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hc_b, h272_b⟩, hlo⟩, hhi⟩, heLo⟩, heHi⟩, hr⟩
    have hc : 0 < c := Nat.le_of_ble_eq_true hc_b
    have h272 : 272 * 16777216 ≤ 100 * xLo24 := Nat.le_of_ble_eq_true h272_b
    have heHiDP : 0 < eHiDen := by
      unfold checkRGeNat at hr; simp only [Bool.and_eq_true] at hr
      exact Nat.le_of_ble_eq_true hr.1.1.2
    have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    set u := ((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216
    set d := u + Real.log (c : ℝ)
    have hexp_d : Real.exp d = (c : ℝ) * Real.exp u := by
      dsimp [d]; rw [Real.exp_add, Real.exp_log hcR, mul_comm]
    have hxLo := (cMulExpLowerCheck_sound hc hlo).2
    have hxHi := (cMulExpUpperCheck_sound hc hhi).2
    rw [← hexp_d] at hxLo hxHi
    have h272R : (272 : ℝ) / 100 ≤ (xLo24 : ℝ) / 16777216 := by
      have : (272 : ℝ) * 16777216 ≤ 100 * (xLo24 : ℝ) := by exact_mod_cast h272
      linarith
    have hd1 : 1 < d := Real.exp_lt_exp.mp (lt_of_lt_of_le exp_one_lt_272 (h272R.trans hxLo))
    have hderiv : negLogThetaDeriv (c : ℝ) u = -fR1 d := by
      unfold negLogThetaDeriv fGlobal1; dsimp [d]; rw [if_pos hd1]
    have hELo := (expLowerCheckNat_sound heLo).2.2.trans (Real.exp_le_exp.mpr hxLo)
    have hEHi : Real.exp (Real.exp d) ≤ (eHiNum : ℝ) / (eHiDen : ℝ) := by
      have h1 := (expMulCheckNat_sound heHi).2.2
      rw [Nat.cast_one, div_one] at h1
      exact (Real.exp_le_exp.mpr hxHi).trans ((le_div_iff₀ (Nat.cast_pos.mpr heHiDP)).mpr (by linarith))
    refine ⟨hc, ?_⟩
    rw [hderiv]
    exact checkRGeNat_spec hd1.le hxLo hELo hEHi hr
  | dual yLo24 yHi24 eLoNum eLoDen eHiNum eHiDen =>
    unfold checkThetaDerivLoNat at h; simp only [Bool.and_eq_true, nat_mul_eq, nat_sub_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc_b, ha_b⟩, h272_b⟩, hyLo_b⟩, hyHi_b⟩, hlo⟩, hhi⟩, heLo⟩, heHi⟩, hr⟩
    have hc : 0 < c := Nat.le_of_ble_eq_true hc_b
    have ha : a24 ≤ 8388608 := Nat.le_of_ble_eq_true ha_b
    have h272 : 272 * 16777216 ≤ 100 * yLo24 := Nat.le_of_ble_eq_true h272_b
    have hyLoP : 0 < yLo24 := Nat.le_of_ble_eq_true hyLo_b
    have hyHiP : 0 < yHi24 := Nat.le_of_ble_eq_true hyHi_b
    have heHiDP : 0 < eHiDen := by
      unfold checkRLeNat at hr; simp only [Bool.and_eq_true] at hr
      exact Nat.le_of_ble_eq_true hr.1.1.2
    obtain ⟨hd1, hderiv, _, hyHi, hELo, hEHi⟩ := deriv_dual_prep hc hyLoP hyHiP heHiDP h272 hlo hhi heLo heHi
    have hle := checkRLeNat_spec hd1.le hyHi hELo hEHi hr
    refine ⟨hc, ?_⟩
    rw [hderiv]
    have hsub : ((8388608 - a24 : Nat) : ℝ) = 8388608 - (a24 : ℝ) := by rw [Nat.cast_sub ha]; norm_num
    rw [hsub] at hle
    linarith

theorem checkThetaDerivHiNat_sound {c dShift b24 : Nat} {cert : ThetaDerivHiCert}
    (h : checkThetaDerivHiNat c dShift b24 cert = true) :
    0 < c ∧ negLogThetaDeriv (c : ℝ) (((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216) ≤ (b24 : ℝ) / 16777216 := by
  cases cert with
  | half =>
    unfold checkThetaDerivHiNat at h; simp only [Bool.and_eq_true] at h
    have hc : 0 < c := Nat.le_of_ble_eq_true h.1
    have hb : (8388608 : ℝ) ≤ (b24 : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h.2
    exact ⟨hc, (negLogThetaDeriv_bounds _).2.trans (by linarith)⟩
  | directTail =>
    unfold checkThetaDerivHiNat at h; simp only [Bool.and_eq_true] at h
    have hc : 0 < c := Nat.le_of_ble_eq_true h.1.1
    have hb : (1 : ℝ) ≤ (b24 : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h.1.2
    have hcv := (cMulExpLowerCheck_sound hc h.2).2
    have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    set u := ((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216
    set d := u + Real.log (c : ℝ)
    have hexp_d : Real.exp d = (c : ℝ) * Real.exp u := by
      dsimp [d]; rw [Real.exp_add, Real.exp_log hcR, mul_comm]
    have hd_ge : Real.log 25 ≤ d := Real.exp_le_exp.mp (by
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 25), hexp_d]; simpa using hcv)
    have hd1 : (1 : ℝ) < Real.log 25 :=
      Real.exp_lt_exp.mp (by rw [Real.exp_log (by norm_num : (0 : ℝ) < 25)]; linarith [exp_one_lt_272])
    have hm := fGlobal1_mono hd_ge
    unfold fGlobal1 at hm
    rw [if_pos hd1, if_pos (lt_of_lt_of_le hd1 hd_ge)] at hm
    have hderiv : negLogThetaDeriv (c : ℝ) u = -fR1 d := by
      unfold negLogThetaDeriv fGlobal1; dsimp [d]; rw [if_pos (lt_of_lt_of_le hd1 hd_ge)]
    refine ⟨hc, ?_⟩
    rw [hderiv]
    linarith [neg_fR1_log25_le]
  | direct xLo24 xHi24 eLoNum eLoDen eHiNum eHiDen =>
    unfold checkThetaDerivHiNat at h; simp only [Bool.and_eq_true, nat_mul_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hc_b, h272_b⟩, hlo⟩, hhi⟩, heLo⟩, heHi⟩, hr⟩
    have hc : 0 < c := Nat.le_of_ble_eq_true hc_b
    have h272 : 272 * 16777216 ≤ 100 * xLo24 := Nat.le_of_ble_eq_true h272_b
    have heHiDP : 0 < eHiDen := by
      unfold checkRLeNat at hr; simp only [Bool.and_eq_true] at hr
      exact Nat.le_of_ble_eq_true hr.1.1.2
    have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    set u := ((dShift : ℝ) - (CUT_SHIFT_C : ℝ)) / 16777216
    set d := u + Real.log (c : ℝ)
    have hexp_d : Real.exp d = (c : ℝ) * Real.exp u := by
      dsimp [d]; rw [Real.exp_add, Real.exp_log hcR, mul_comm]
    have hxLo := (cMulExpLowerCheck_sound hc hlo).2
    have hxHi := (cMulExpUpperCheck_sound hc hhi).2
    rw [← hexp_d] at hxLo hxHi
    have h272R : (272 : ℝ) / 100 ≤ (xLo24 : ℝ) / 16777216 := by
      have : (272 : ℝ) * 16777216 ≤ 100 * (xLo24 : ℝ) := by exact_mod_cast h272
      linarith
    have hd1 : 1 < d := Real.exp_lt_exp.mp (lt_of_lt_of_le exp_one_lt_272 (h272R.trans hxLo))
    have hderiv : negLogThetaDeriv (c : ℝ) u = -fR1 d := by
      unfold negLogThetaDeriv fGlobal1; dsimp [d]; rw [if_pos hd1]
    have hELo := (expLowerCheckNat_sound heLo).2.2.trans (Real.exp_le_exp.mpr hxLo)
    have hEHi : Real.exp (Real.exp d) ≤ (eHiNum : ℝ) / (eHiDen : ℝ) := by
      have h1 := (expMulCheckNat_sound heHi).2.2
      rw [Nat.cast_one, div_one] at h1
      exact (Real.exp_le_exp.mpr hxHi).trans ((le_div_iff₀ (Nat.cast_pos.mpr heHiDP)).mpr (by linarith))
    refine ⟨hc, ?_⟩
    rw [hderiv]
    exact checkRLeNat_spec hd1.le hxHi hELo hEHi hr
  | dual yLo24 yHi24 eLoNum eLoDen eHiNum eHiDen =>
    unfold checkThetaDerivHiNat at h; simp only [Bool.and_eq_true, nat_mul_eq, nat_sub_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc_b, hb_b⟩, h272_b⟩, hyLo_b⟩, hyHi_b⟩, hlo⟩, hhi⟩, heLo⟩, heHi⟩, hr⟩
    have hc : 0 < c := Nat.le_of_ble_eq_true hc_b
    have hb : b24 ≤ 8388608 := Nat.le_of_ble_eq_true hb_b
    have h272 : 272 * 16777216 ≤ 100 * yLo24 := Nat.le_of_ble_eq_true h272_b
    have hyLoP : 0 < yLo24 := Nat.le_of_ble_eq_true hyLo_b
    have hyHiP : 0 < yHi24 := Nat.le_of_ble_eq_true hyHi_b
    have heHiDP : 0 < eHiDen := by
      unfold checkRGeNat at hr; simp only [Bool.and_eq_true] at hr
      exact Nat.le_of_ble_eq_true hr.1.1.2
    obtain ⟨hd1, hderiv, hyLo, _, hELo, hEHi⟩ := deriv_dual_prep hc hyLoP hyHiP heHiDP h272 hlo hhi heLo heHi
    have hge := checkRGeNat_spec hd1.le hyLo hELo hEHi hr
    refine ⟨hc, ?_⟩
    rw [hderiv]
    have hsub : ((8388608 - b24 : Nat) : ℝ) = 8388608 - (b24 : ℝ) := by rw [Nat.cast_sub hb]; norm_num
    rw [hsub] at hge
    linarith

#print axioms log_theta3_subgradient
#print axioms checkThetaDerivLoNat_sound
#print axioms checkThetaDerivHiNat_sound

end HermiteSVP.Bkz.Theta3Convex
