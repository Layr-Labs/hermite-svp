import Submission.ReverseMinkowski.ExactD2
import Submission.ReverseMinkowski.VerifiedBounds
import Submission.Bkz.BkzChernoffPrecond

/-!
# Sharp Reverse Minkowski → Enumeration Pair Bridge (`EnumPairBridge`)

Bridges our formally verified Sharp Reverse Minkowski theorems (`PoissonLaguerre`, `Core`,
`ExactD2`, `VerifiedBounds`) directly to `HermiteSVP.Bkz.Chernoff.theta3` for shifted
2D LLL-reduced enumeration pairs `(j, j + 1)`:

1. `rhoPrimal_shift_le`: Banaszczyk's exact `d`-dimensional shifted discrete Gaussian inequality
   `∑_{v ∈ ℤ^d} exp(-π ‖R v + c‖² / s²) ≤ ρ_s(R)` for every upper-triangular `R`, every `s > 0`,
   and every shift `c ∈ ℝ^d` (derived directly from `complex_tsum_gaussian_upperTriangular`).
2. `rhoPrimal_all_s_of_one`: All-`s` Sharp Reverse Minkowski bound from `ρ_1(R) ≤ B` and
   `λ_1(R), λ_1(R^*) ≥ 1`.
3. `rhoPrimal_idMat2_eq_theta3_sq`: `ρ_s(ℤ²) = θ_3(π / s²)²`.
4. `lll_pair_finset_sum_le_exact_d2`: For any 2D LLL-reduced pair `(D0, D1, μ)` with
   `|μ| ≤ 502/1000`, `(945/1000) D0 ≤ μ² D0 + D1`, `D0 ≤ (144/100) D1`, and
   `(1000/945)² D1 ≤ D0`, applies `ExactD2.exact_rm_d2` + `rhoPrimal_shift_le` to prove:
   `∑_{(t0, t1) ∈ S} exp(-c (D0 (t0 + μ t1 + ξ0)² + D1 (t1 + ξ1)²) / R_ref) ≤ θ_3(c √(D0 D1) / R_ref)²`.
5. `lll_pair_finset_sum_le_uncond` & `lll_pair_finset_sum_le_geom_mean`: Unconditional 2-case
   LLL pair bounds (eliminating the `D0 / D1` threshold when `g1 ≤ (945/1000)^4 g0`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

namespace ReverseMinkowski.EnumPairBridge

open scoped BigOperators
open ReverseMinkowski.PoissonLaguerre ReverseMinkowski.Core ReverseMinkowski.ExactD2
open HermiteSVP.Bkz.Chernoff

/-! ## Section 1: Exact `d`-Dimensional Shifted Gaussian Inequality (Banaszczyk) -/

private lemma norm_cexp_real_add_imag' (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I)‖ = Real.exp a := by
  rw [Complex.norm_exp]
  simp

/-- **Banaszczyk's Shifted Discrete Gaussian Inequality** in arbitrary dimension `d`:
    for every upper-triangular `R` with positive diagonal, every `s > 0`, and every shift `c : Fin d → ℝ`,
    `∑'_{v ∈ ℤ^d} exp(-π ‖R v + c‖² / s²) ≤ ρ_s(R)`. -/
theorem rhoPrimal_shift_le {d : Nat} (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {s : ℝ} (hs : 0 < s) (c : Fin d → ℝ) :
    (∑' v : Fin d → ℤ, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v c)) ≤ rhoPrimal R s := by
  have ht : 0 < 1 / s ^ 2 := by positivity
  have hsumL : Summable (fun v : Fin d → ℤ => Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v c)) :=
    (primal_gaussian_summable_and_le d R hR_upper hR_pos ht c).1
  have hsumR_real : Summable (fun w : Fin d → ℤ => Real.exp (-Real.pi / (1 / s ^ 2) * dualSq R w 0)) :=
    (dual_gaussian_summable_and_le d R hR_pos ht 0).1
  let gR : (Fin d → ℤ) → ℂ := fun w =>
    Complex.exp (((-Real.pi / (1 / s ^ 2) * dualSq R w 0 : ℝ) : ℂ) +
      ((2 * Real.pi * ∑ i : Fin d, c i * dualCoord d R w 0 i : ℝ) : ℂ) * Complex.I)
  have hsumR_C : Summable gR :=
    Summable.of_norm <| by
      simpa only [gR, norm_cexp_real_add_imag'] using hsumR_real
  have hP := complex_tsum_gaussian_upperTriangular d R hR_upper hR_pos ht c 0
  have hL_eq :
      (∑' v : Fin d → ℤ,
        Complex.exp (((-Real.pi * (1 / s ^ 2) * primalSq R v c : ℝ) : ℂ) +
          ((2 * Real.pi * ∑ j : Fin d, (0 : Fin d → ℝ) j * (v j : ℝ) : ℝ) : ℂ) * Complex.I)) =
      ((∑' v : Fin d → ℤ, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v c) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun v => ?_
    simp [Complex.ofReal_exp]
  rw [hL_eq] at hP
  have hL_nonneg : 0 ≤ ∑' v : Fin d → ℤ, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v c) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  have hnorm_eq :
      ‖((∑' v : Fin d → ℤ, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v c) : ℝ) : ℂ)‖ =
      ∑' v : Fin d → ℤ, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v c) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hL_nonneg]
  have hcoef_pos : 0 < (∏ i : Fin d, R i i) * (1 / s ^ 2) ^ ((d : ℝ) / 2) :=
    mul_pos (Finset.prod_pos fun i _ => hR_pos i) (Real.rpow_pos_of_pos ht _)
  have hnorm_coef :
      ‖(1 / (((∏ i : Fin d, R i i) * (1 / s ^ 2) ^ ((d : ℝ) / 2) : ℝ) : ℂ))‖ =
      1 / ((∏ i : Fin d, R i i) * (1 / s ^ 2) ^ ((d : ℝ) / 2)) := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hcoef_pos.le]
  have htri : ‖∑' w : Fin d → ℤ, gR w‖ ≤ ∑' w : Fin d → ℤ, ‖gR w‖ :=
    norm_tsum_le_tsum_norm hsumR_C.norm
  have hnorm_gR : (∑' w : Fin d → ℤ, ‖gR w‖) = ∑' w : Fin d → ℤ, Real.exp (-Real.pi / (1 / s ^ 2) * dualSq R w 0) :=
    tsum_congr fun w => norm_cexp_real_add_imag' _ _
  have hbound :
      (∑' v : Fin d → ℤ, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v c)) ≤
      (1 / ((∏ i : Fin d, R i i) * (1 / s ^ 2) ^ ((d : ℝ) / 2))) *
        ∑' w : Fin d → ℤ, Real.exp (-Real.pi / (1 / s ^ 2) * dualSq R w 0) := by
    calc (∑' v : Fin d → ℤ, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v c))
        = ‖((∑' v : Fin d → ℤ, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v c) : ℝ) : ℂ)‖ := hnorm_eq.symm
      _ = ‖(1 / (((∏ i : Fin d, R i i) * (1 / s ^ 2) ^ ((d : ℝ) / 2) : ℝ) : ℂ)) * ∑' w, gR w‖ := by rw [hP]
      _ = ‖(1 / (((∏ i : Fin d, R i i) * (1 / s ^ 2) ^ ((d : ℝ) / 2) : ℝ) : ℂ))‖ * ‖∑' w, gR w‖ := norm_mul _ _
      _ = (1 / ((∏ i : Fin d, R i i) * (1 / s ^ 2) ^ ((d : ℝ) / 2))) * ‖∑' w, gR w‖ := by rw [hnorm_coef]
      _ ≤ (1 / ((∏ i : Fin d, R i i) * (1 / s ^ 2) ^ ((d : ℝ) / 2))) * ∑' w, ‖gR w‖ :=
          mul_le_mul_of_nonneg_left htri (one_div_nonneg.mpr hcoef_pos.le)
      _ = (1 / ((∏ i : Fin d, R i i) * (1 / s ^ 2) ^ ((d : ℝ) / 2))) *
            ∑' w, Real.exp (-Real.pi / (1 / s ^ 2) * dualSq R w 0) := by rw [hnorm_gR]
  have hP0 := gaussian_poisson_upperTriangular R hR_upper hR_pos ht
  unfold rhoPrimal
  linarith

/-- Finite-sum form of Banaszczyk's shifted discrete Gaussian inequality. -/
theorem finset_sum_shift_le_rhoPrimal {d : Nat} (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    {s : ℝ} (hs : 0 < s) (c : Fin d → ℝ) (S : Finset (Fin d → ℤ)) :
    (∑ v ∈ S, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v c)) ≤ rhoPrimal R s := by
  have ht : 0 < 1 / s ^ 2 := by positivity
  have hsumL : Summable (fun v : Fin d → ℤ => Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R v c)) :=
    (primal_gaussian_summable_and_le d R hR_upper hR_pos ht c).1
  exact (hsumL.sum_le_tsum S (fun _ _ => (Real.exp_pos _).le)).trans
    (rhoPrimal_shift_le R hR_upper hR_pos hs c)

/-! ## Section 2: All-`s` Sharp Reverse Minkowski Bound from `ρ_1(R) ≤ B` -/

private lemma tsum_split_zero {α : Type*} [Zero α] [DecidableEq α] {f : α → ℝ} (hf : Summable f) :
    (∑' x : α, f x) = f 0 + ∑' x : α, if x = 0 then 0 else f x :=
  hf.tsum_eq_add_tsum_ite 0

/-- Exact all-`s` Sharp Reverse Minkowski corollary for any dimension `d`:
    if `det(R) = 1`, `λ_1(R) ≥ 1`, `λ_1(R^*) ≥ 1`, and `ρ_1(R) ≤ B`, then:
    - for `0 < s ≤ 1`: `ρ_s(R) ≤ 1 + exp(-π (1 / s² - 1)) * (B - 1)`;
    - for `1 ≤ s`: `ρ_s(R) ≤ s^d * (1 + exp(-π (s² - 1)) * (B - 1))`. -/
theorem rhoPrimal_all_s_of_one {d : Nat} (R : Fin d → Fin d → ℝ)
    (hR_upper : ∀ i j, j < i → R i j = 0) (hR_pos : ∀ i, 0 < R i i)
    (hdet : upperDet R = 1)
    (hlam1 : ∀ v : Fin d → ℤ, v ≠ 0 → 1 ≤ primalSq R v 0)
    (hlam1_dual : ∀ w : Fin d → ℤ, w ≠ 0 → 1 ≤ dualSq R w 0)
    {B : ℝ} (hB : rhoPrimal R 1 ≤ B) {s : ℝ} (hs : 0 < s) :
    (s ≤ 1 → rhoPrimal R s ≤ 1 + Real.exp (-Real.pi * (1 / s ^ 2 - 1)) * (B - 1)) ∧
    (1 ≤ s → rhoPrimal R s ≤ s ^ d * (1 + Real.exp (-Real.pi * (s ^ 2 - 1)) * (B - 1))) := by
  have hle1 : ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      rhoPrimal R t ≤ 1 + Real.exp (-Real.pi * (1 / t ^ 2 - 1)) * (B - 1) := by
    intro t ht ht1
    have hsum_t := rhoPrimal_summable R hR_upper hR_pos ht
    have hsum_1 := rhoPrimal_summable R hR_upper hR_pos one_pos
    have h0_t : Real.exp (-Real.pi * (1 / t ^ 2) * primalSq R 0 0) = 1 := by simp [primalSq_zero]
    have h0_1 : Real.exp (-Real.pi * (1 / (1 : ℝ) ^ 2) * primalSq R 0 0) = 1 := by simp [primalSq_zero]
    have hsplit_t : rhoPrimal R t =
        1 + ∑' v : Fin d → ℤ, if v = 0 then 0 else Real.exp (-Real.pi * (1 / t ^ 2) * primalSq R v 0) := by
      unfold rhoPrimal; rw [tsum_split_zero hsum_t, h0_t]
    have hsplit_1 : rhoPrimal R 1 =
        1 + ∑' v : Fin d → ℤ, if v = 0 then 0 else Real.exp (-Real.pi * (1 / (1 : ℝ) ^ 2) * primalSq R v 0) := by
      unfold rhoPrimal; rw [tsum_split_zero hsum_1, h0_1]
    have hsub_t : Summable (fun v : Fin d → ℤ =>
        if v = 0 then 0 else Real.exp (-Real.pi * (1 / t ^ 2) * primalSq R v 0)) :=
      Summable.of_nonneg_of_le (fun v => by split_ifs <;> positivity)
        (fun v => by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) hsum_t
    have hsub_1 : Summable (fun v : Fin d → ℤ =>
        if v = 0 then 0 else Real.exp (-Real.pi * (1 / (1 : ℝ) ^ 2) * primalSq R v 0)) :=
      Summable.of_nonneg_of_le (fun v => by split_ifs <;> positivity)
        (fun v => by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) hsum_1
    have hdiff_nn : 0 ≤ 1 / t ^ 2 - 1 := by
      rw [sub_nonneg, one_le_div (sq_pos_of_pos ht)]
      nlinarith
    have hterm : ∀ v : Fin d → ℤ,
        (if v = 0 then (0 : ℝ) else Real.exp (-Real.pi * (1 / t ^ 2) * primalSq R v 0)) ≤
        Real.exp (-Real.pi * (1 / t ^ 2 - 1)) *
          (if v = 0 then (0 : ℝ) else Real.exp (-Real.pi * (1 / (1 : ℝ) ^ 2) * primalSq R v 0)) := by
      intro v
      by_cases hv : v = 0
      · simp [hv]
      · simp only [hv, ↓reduceIte]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hv1 : 1 ≤ primalSq R v 0 := hlam1 v hv
        have hprod : 0 ≤ (1 / t ^ 2 - 1) * (primalSq R v 0 - 1) := mul_nonneg hdiff_nn (sub_nonneg.mpr hv1)
        nlinarith [Real.pi_pos, hprod]
    have htsum_le :
        (∑' v : Fin d → ℤ, if v = 0 then 0 else Real.exp (-Real.pi * (1 / t ^ 2) * primalSq R v 0)) ≤
        Real.exp (-Real.pi * (1 / t ^ 2 - 1)) *
          (∑' v : Fin d → ℤ, if v = 0 then 0 else Real.exp (-Real.pi * (1 / (1 : ℝ) ^ 2) * primalSq R v 0)) := by
      rw [← tsum_mul_left]
      exact hsub_t.tsum_le_tsum hterm (hsub_1.mul_left _)
    have hsub_le_B : (∑' v : Fin d → ℤ, if v = 0 then 0 else Real.exp (-Real.pi * (1 / (1 : ℝ) ^ 2) * primalSq R v 0)) ≤ B - 1 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub_le_B (Real.exp_pos (-Real.pi * (1 / t ^ 2 - 1))).le
    linarith
  refine ⟨fun hs1 => hle1 hs hs1, fun hs1 => ?_⟩
  rw [rhoPrimal_poisson R hR_upper hR_pos hs, hdet, div_one]
  have hsum_d := rhoDual_summable R hR_upper hR_pos (one_div_pos.mpr hs)
  have hsum_d1 := rhoDual_summable R hR_upper hR_pos one_pos
  have h0_d : Real.exp (-Real.pi * (1 / (1 / s) ^ 2) * dualSq R 0 0) = 1 := by simp [dualSq_zero]
  have h0_d1 : Real.exp (-Real.pi * (1 / (1 : ℝ) ^ 2) * dualSq R 0 0) = 1 := by simp [dualSq_zero]
  have hsplit_d : rhoDual R (1 / s) =
      1 + ∑' w : Fin d → ℤ, if w = 0 then 0 else Real.exp (-Real.pi * (1 / (1 / s) ^ 2) * dualSq R w 0) := by
    unfold rhoDual; rw [tsum_split_zero hsum_d, h0_d]
  have hsplit_d1 : rhoDual R 1 =
      1 + ∑' w : Fin d → ℤ, if w = 0 then 0 else Real.exp (-Real.pi * (1 / (1 : ℝ) ^ 2) * dualSq R w 0) := by
    unfold rhoDual; rw [tsum_split_zero hsum_d1, h0_d1]
  have hsub_d : Summable (fun w : Fin d → ℤ =>
      if w = 0 then 0 else Real.exp (-Real.pi * (1 / (1 / s) ^ 2) * dualSq R w 0)) :=
    Summable.of_nonneg_of_le (fun w => by split_ifs <;> positivity)
      (fun w => by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) hsum_d
  have hsub_d1 : Summable (fun w : Fin d → ℤ =>
      if w = 0 then 0 else Real.exp (-Real.pi * (1 / (1 : ℝ) ^ 2) * dualSq R w 0)) :=
    Summable.of_nonneg_of_le (fun w => by split_ifs <;> positivity)
      (fun w => by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) hsum_d1
  have hterm : ∀ w : Fin d → ℤ,
      (if w = 0 then (0 : ℝ) else Real.exp (-Real.pi * (1 / (1 / s) ^ 2) * dualSq R w 0)) ≤
      Real.exp (-Real.pi * (s ^ 2 - 1)) *
        (if w = 0 then (0 : ℝ) else Real.exp (-Real.pi * (1 / (1 : ℝ) ^ 2) * dualSq R w 0)) := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hw1 : 1 ≤ dualSq R w 0 := hlam1_dual w hw
      have hinv : 1 / (1 / s) ^ 2 = s ^ 2 := by field_simp [hs.ne']
      rw [hinv]
      have hprod : 0 ≤ (s ^ 2 - 1) * (dualSq R w 0 - 1) := mul_nonneg (by nlinarith) (sub_nonneg.mpr hw1)
      nlinarith [Real.pi_pos, hprod]
  have htsum_le :
      (∑' w : Fin d → ℤ, if w = 0 then 0 else Real.exp (-Real.pi * (1 / (1 / s) ^ 2) * dualSq R w 0)) ≤
      Real.exp (-Real.pi * (s ^ 2 - 1)) *
        (∑' w : Fin d → ℤ, if w = 0 then 0 else Real.exp (-Real.pi * (1 / (1 : ℝ) ^ 2) * dualSq R w 0)) := by
    rw [← tsum_mul_left]
    exact hsub_d.tsum_le_tsum hterm (hsub_d1.mul_left _)
  have hdual1_eq : rhoDual R 1 = rhoPrimal R 1 := (rhoPrimal_one_eq_dual R hR_upper hR_pos hdet).symm
  have hsub_le_B : (∑' w : Fin d → ℤ, if w = 0 then 0 else Real.exp (-Real.pi * (1 / (1 : ℝ) ^ 2) * dualSq R w 0)) ≤ B - 1 := by
    linarith
  have hd_le : rhoDual R (1 / s) ≤ 1 + Real.exp (-Real.pi * (s ^ 2 - 1)) * (B - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hsub_le_B (Real.exp_pos (-Real.pi * (s ^ 2 - 1))).le
    linarith
  exact mul_le_mul_of_nonneg_left hd_le (pow_nonneg hs.le d)

/-! ## Section 3: Exact `ρ_s(ℤ²) = θ_3(π / s²)²` Identity -/

private lemma summable_exp_neg_int_sq' {a : ℝ} (ha : 0 < a) :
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
  exact ⟨by simpa only [Int.cast_natCast] using hnat,
         by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat⟩

/-- Exact identity `ρ_s(ℤ²) = θ_3(π / s²)²` linking `ReverseMinkowski.Core.rhoPrimal` to
    `HermiteSVP.Bkz.Chernoff.theta3`. -/
theorem rhoPrimal_idMat2_eq_theta3_sq {s : ℝ} (hs : 0 < s) :
    rhoPrimal (idMat 2) s = (theta3 (Real.pi / s ^ 2)) ^ 2 := by
  have ha : 0 < Real.pi / s ^ 2 := div_pos Real.pi_pos (sq_pos_of_pos hs)
  have h1d : Summable (fun n : ℤ => Real.exp (-(Real.pi / s ^ 2) * (n : ℝ) ^ 2)) :=
    summable_exp_neg_int_sq' ha
  let e : ℤ × ℤ ≃ (Fin 2 → ℤ) := {
    toFun := fun p => Fin.cons p.1 (Fin.cons p.2 finZeroElim)
    invFun := fun v => (v 0, v 1)
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun v => by
      funext i; fin_cases i <;> rfl
  }
  have hterm : ∀ p : ℤ × ℤ,
      Real.exp (-Real.pi * (1 / s ^ 2) * primalSq (idMat 2) (e p) 0) =
      Real.exp (-(Real.pi / s ^ 2) * (p.1 : ℝ) ^ 2) * Real.exp (-(Real.pi / s ^ 2) * (p.2 : ℝ) ^ 2) := by
    intro ⟨v0, v1⟩
    rw [← Real.exp_add]
    congr 1
    have h0 : e (v0, v1) 0 = v0 := rfl
    have h1 : e (v0, v1) 1 = v1 := rfl
    have hp : primalSq (idMat 2) (e (v0, v1)) 0 = (v0 : ℝ) ^ 2 + (v1 : ℝ) ^ 2 := by
      simp only [primalSq, Fin.sum_univ_two, h0, h1, idMat, Pi.zero_apply]
      norm_num
    rw [hp]; ring
  have hsum_id : Summable (fun v : Fin 2 → ℤ => Real.exp (-Real.pi * (1 / s ^ 2) * primalSq (idMat 2) v 0)) :=
    rhoPrimal_summable (idMat 2)
      (fun i j hij => by simp [idMat, ne_of_gt hij])
      (fun i => by simp [idMat]) hs
  have hsum_prod : Summable (fun p : ℤ × ℤ =>
      Real.exp (-(Real.pi / s ^ 2) * (p.1 : ℝ) ^ 2) * Real.exp (-(Real.pi / s ^ 2) * (p.2 : ℝ) ^ 2)) := by
    have h := e.summable_iff.mpr hsum_id
    exact h.congr (fun p => hterm p)
  unfold rhoPrimal theta3
  rw [← e.tsum_eq]
  simp_rw [hterm]
  rw [hsum_prod.tsum_prod]
  simp_rw [tsum_mul_left, tsum_mul_right, sq]

/-! ## Section 4: Sharp 2D Reverse Minkowski Bound for Shifted LLL-Reduced Pairs -/

/-- **Exact 2D Reverse Minkowski Shifted Pair Theorem (`ExactD2.exact_rm_d2` + `rhoPrimal_shift_le`)**:
    For ANY 2D LLL-reduced pair `(D0, D1, μ)` with `|μ| ≤ 502/1000`, `(945/1000) D0 ≤ μ² D0 + D1`,
    `D0 ≤ (144/100) D1`, and `(1000/945)² D1 ≤ D0`, EVERY `c > 0, R_ref > 0`, EVERY shift `(ξ0, ξ1)`,
    and EVERY finite set `S : Finset (ℤ × ℤ)`:
    `∑_{(t0, t1) ∈ S} exp(-c (D0 (t0 + μ t1 + ξ0)² + D1 (t1 + ξ1)²) / R_ref) ≤ θ_3(c √(D0 D1) / R_ref)²`. -/
theorem lll_pair_finset_sum_le_exact_d2
    {D0 D1 μ c R_ref ξ0 ξ1 : ℝ}
    (hD0 : 0 < D0) (hD1 : 0 < D1) (hc : 0 < c) (hR : 0 < R_ref)
    (hmu : |μ| ≤ 502 / 1000)
    (hlov : (945 / 1000) * D0 ≤ μ ^ 2 * D0 + D1)
    (halpha : D0 ≤ (144 / 100) * D1)
    (hratio : ((1000 : ℝ) / 945) ^ 2 * D1 ≤ D0)
    (S : Finset (ℤ × ℤ)) :
    (∑ p ∈ S, Real.exp (-c * (D0 * ((p.1 : ℝ) + μ * (p.2 : ℝ) + ξ0) ^ 2 +
                              D1 * ((p.2 : ℝ) + ξ1) ^ 2) / R_ref))
      ≤ (theta3 (c * Real.sqrt (D0 * D1) / R_ref)) ^ 2 := by
  set g : ℝ := Real.sqrt (D0 * D1)
  have hg_pos : 0 < g := Real.sqrt_pos.mpr (mul_pos hD0 hD1)
  set q : ℝ := Real.sqrt (D0 / D1)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos hD0 hD1)
  have hq_ge : (1000 : ℝ) / 945 ≤ q := by
    have h1 : ((1000 : ℝ) / 945) ^ 2 ≤ D0 / D1 := (le_div_iff₀ hD1).mpr hratio
    calc (1000 : ℝ) / 945 = Real.sqrt (((1000 : ℝ) / 945) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (D0 / D1) := Real.sqrt_le_sqrt h1
  have hq_le : q ≤ 12 / 10 := by
    have h1 : D0 / D1 ≤ (12 / 10 : ℝ) ^ 2 := by
      rw [div_le_iff₀ hD1]; linarith
    calc q = Real.sqrt (D0 / D1) := rfl
      _ ≤ Real.sqrt ((12 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 12 / 10 := Real.sqrt_sq (by norm_num)
  have hD0_div_g : D0 / g = q := by
    rw [div_eq_iff hg_pos.ne']
    have hmul : q * g = Real.sqrt ((D0 / D1) * (D0 * D1)) := (Real.sqrt_mul (div_pos hD0 hD1).le _).symm
    have hsimp : (D0 / D1) * (D0 * D1) = D0 ^ 2 := by field_simp [hD1.ne']
    rw [hmul, hsimp, Real.sqrt_sq hD0.le]
  have hD1_div_g : D1 / g = 1 / q := by
    rw [div_eq_div_iff hg_pos.ne' hq_pos.ne', one_mul]
    calc D1 * q = Real.sqrt (D1 ^ 2) * Real.sqrt (D0 / D1) := by rw [Real.sqrt_sq hD1.le]
      _ = Real.sqrt (D1 ^ 2 * (D0 / D1)) := (Real.sqrt_mul (sq_nonneg D1) _).symm
      _ = g := by congr 1; field_simp [hD1.ne']
  set r0 : ℝ := Real.sqrt q
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr hq_pos
  have hr0_sq : r0 ^ 2 = q := Real.sq_sqrt hq_pos.le
  let R' : Fin 2 → Fin 2 → ℝ := fun i j =>
    match i.val, j.val with
    | 0, 0 => r0
    | 0, 1 => μ * r0
    | _, 1 => 1 / r0
    | _, _ => 0
  have hUp : ∀ i j : Fin 2, j < i → R' i j = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [R']
  have hPos : ∀ i : Fin 2, 0 < R' i i := by
    intro i; fin_cases i
    · exact hr0_pos
    · exact one_div_pos.mpr hr0_pos
  have hDet : R' 0 0 * R' 1 1 = 1 := by
    change r0 * (1 / r0) = 1
    field_simp [hr0_pos.ne']
  have hprimal_eq : ∀ (v : Fin 2 → ℤ) (c_sh : Fin 2 → ℝ),
      primalSq R' v c_sh =
      q * ((v 0 : ℝ) + μ * (v 1 : ℝ) + c_sh 0 / r0) ^ 2 +
      (1 / q) * ((v 1 : ℝ) + r0 * c_sh 1) ^ 2 := by
    intro v c_sh
    have h0 : (r0 * (v 0 : ℝ) + μ * r0 * (v 1 : ℝ) + c_sh 0) ^ 2 =
        r0 ^ 2 * ((v 0 : ℝ) + μ * (v 1 : ℝ) + c_sh 0 / r0) ^ 2 := by
      have hlin : r0 * (v 0 : ℝ) + μ * r0 * (v 1 : ℝ) + c_sh 0 =
          r0 * ((v 0 : ℝ) + μ * (v 1 : ℝ) + c_sh 0 / r0) := by field_simp [hr0_pos.ne']
      rw [hlin, mul_pow]
    have h1 : (0 * (v 0 : ℝ) + 1 / r0 * (v 1 : ℝ) + c_sh 1) ^ 2 =
        (1 / r0 ^ 2) * ((v 1 : ℝ) + r0 * c_sh 1) ^ 2 := by
      have hlin : 0 * (v 0 : ℝ) + 1 / r0 * (v 1 : ℝ) + c_sh 1 =
          (1 / r0) * ((v 1 : ℝ) + r0 * c_sh 1) := by field_simp [hr0_pos.ne']; ring
      rw [hlin, mul_pow, one_div, one_div, inv_pow]
    have hdef : primalSq R' v c_sh =
        (r0 * (v 0 : ℝ) + μ * r0 * (v 1 : ℝ) + c_sh 0) ^ 2 +
        (0 * (v 0 : ℝ) + 1 / r0 * (v 1 : ℝ) + c_sh 1) ^ 2 := by
      simp only [primalSq, Fin.sum_univ_two]; rfl
    rw [hdef, h0, h1, hr0_sq]
  have hShort : ∀ v : Fin 2 → ℤ, v ≠ 0 → 1 ≤ primalSq R' v 0 := by
    intro v hv
    rw [hprimal_eq v 0]
    simp only [Pi.zero_apply, zero_div, mul_zero, add_zero]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h0; apply hv; funext i; fin_cases i <;> assumption
      have hv0_sq : (1 : ℝ) ≤ (v 0 : ℝ) ^ 2 := by
        have h1 : (1 : ℤ) ≤ (v 0) ^ 2 := by
          rcases lt_or_gt_of_ne hv0 with hlt | hgt <;> nlinarith
        exact_mod_cast h1
      rw [hv1]; simp only [Int.cast_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      nlinarith
    · by_cases hv1_abs : v 1 = 1 ∨ v 1 = -1
      · by_cases hv0 : v 0 = 0
        · rw [hv0]
          have hv1_sq : ((v 1 : ℝ)) ^ 2 = 1 := by
            rcases hv1_abs with h | h <;> rw [h] <;> norm_num
          have hval : q * ((0 : ℝ) + μ * (v 1 : ℝ)) ^ 2 + 1 / q * (v 1 : ℝ) ^ 2 =
              (μ ^ 2 * D0 + D1) / g := by
            rw [zero_add, mul_pow, hv1_sq, mul_one, mul_one, ← hD1_div_g, ← hD0_div_g]
            ring
          rw [Int.cast_zero, hval]
          have hlov_div : (945 / 1000 : ℝ) * q ≤ (μ ^ 2 * D0 + D1) / g := by
            rw [← hD0_div_g, mul_div_assoc']
            exact div_le_div_of_nonneg_right hlov hg_pos.le
          nlinarith
        · have hv0_abs : (1 : ℝ) ≤ |(v 0 : ℝ)| := by
            have h1 : (1 : ℤ) ≤ |v 0| := Int.one_le_abs hv0
            exact_mod_cast h1
          have hv1_abs1 : |(v 1 : ℝ)| = 1 := by
            rcases hv1_abs with h | h <;> rw [h] <;> norm_num
          have htri : (498 / 1000 : ℝ) ≤ |(v 0 : ℝ) + μ * (v 1 : ℝ)| := by
            have h1 : |(v 0 : ℝ)| - |μ * (v 1 : ℝ)| ≤ |(v 0 : ℝ) + μ * (v 1 : ℝ)| := by
              have := abs_sub_abs_le_abs_sub (v 0 : ℝ) (-(μ * (v 1 : ℝ)))
              simpa [sub_neg_eq_add, abs_neg] using this
            rw [abs_mul, hv1_abs1, mul_one] at h1
            linarith
          have hsq_lb : (498 / 1000 : ℝ) ^ 2 ≤ ((v 0 : ℝ) + μ * (v 1 : ℝ)) ^ 2 := by
            have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 498 / 1000) htri 2
            rwa [sq_abs] at hpow
          have hv1_sq : (v 1 : ℝ) ^ 2 = 1 := by
            rcases hv1_abs with h | h <;> rw [h] <;> norm_num
          have hinv_q : (10 / 12 : ℝ) ≤ 1 / q := by
            rw [div_le_div_iff₀ (by norm_num) hq_pos]; linarith
          rw [hv1_sq, mul_one]
          nlinarith
      · have hv1_sq : (4 : ℝ) ≤ (v 1 : ℝ) ^ 2 := by
          have h1 : v 1 ≤ -2 ∨ 2 ≤ v 1 := by omega
          have hZ : (4 : ℤ) ≤ (v 1) ^ 2 := by
            rcases h1 with h | h <;> nlinarith
          exact_mod_cast hZ
        have hinv_q : (10 / 12 : ℝ) ≤ 1 / q := by
          rw [div_le_div_iff₀ (by norm_num) hq_pos]; linarith
        nlinarith [sq_nonneg ((v 0 : ℝ) + μ * (v 1 : ℝ))]
  set s : ℝ := Real.sqrt (Real.pi * R_ref / (c * g))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (mul_pos Real.pi_pos hR) (mul_pos hc hg_pos))
  have hs_sq : s ^ 2 = Real.pi * R_ref / (c * g) :=
    Real.sq_sqrt (div_pos (mul_pos Real.pi_pos hR) (mul_pos hc hg_pos)).le
  have hpi_s : Real.pi / s ^ 2 = c * g / R_ref := by
    rw [hs_sq]; field_simp [Real.pi_pos.ne', hR.ne', hc.ne', hg_pos.ne']
  let c_sh : Fin 2 → ℝ := Fin.cons (r0 * ξ0) (Fin.cons (ξ1 / r0) finZeroElim)
  let emb : ℤ × ℤ ↪ (Fin 2 → ℤ) := {
    toFun := fun p => Fin.cons p.1 (Fin.cons p.2 finZeroElim)
    inj' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      change a1 = a2 at h0
      change b1 = b2 at h1
      exact Prod.ext h0 h1
  }
  have hsum_eq :
      (∑ p ∈ S, Real.exp (-c * (D0 * ((p.1 : ℝ) + μ * (p.2 : ℝ) + ξ0) ^ 2 +
                                D1 * ((p.2 : ℝ) + ξ1) ^ 2) / R_ref)) =
      (∑ v ∈ S.map emb, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R' v c_sh)) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [hprimal_eq (emb p) c_sh]
    have h0 : emb p 0 = p.1 := rfl
    have h1 : emb p 1 = p.2 := rfl
    have hc0 : c_sh 0 / r0 = ξ0 := by
      change (r0 * ξ0) / r0 = ξ0; field_simp [hr0_pos.ne']
    have hc1 : r0 * c_sh 1 = ξ1 := by
      change r0 * (ξ1 / r0) = ξ1; field_simp [hr0_pos.ne']
    rw [h0, h1, hc0, hc1, ← hD1_div_g, ← hD0_div_g]
    have hpi_s' : -Real.pi * (1 / s ^ 2) = -(c * g / R_ref) := by
      rw [← hpi_s]; ring
    rw [hpi_s']
    field_simp [hg_pos.ne', hR.ne']
  rw [hsum_eq]
  calc (∑ v ∈ S.map emb, Real.exp (-Real.pi * (1 / s ^ 2) * primalSq R' v c_sh))
      ≤ rhoPrimal R' s := finset_sum_shift_le_rhoPrimal R' hUp hPos hs_pos c_sh (S.map emb)
    _ ≤ rhoPrimal (idMat 2) s := exact_rm_d2 R' hUp hPos hDet hShort hs_pos
    _ = (theta3 (Real.pi / s ^ 2)) ^ 2 := rhoPrimal_idMat2_eq_theta3_sq hs_pos
    _ = (theta3 (c * g / R_ref)) ^ 2 := by rw [hpi_s]

/-- Helper: iterated 1D shifted Gaussian bound on any `Finset (ℤ × ℤ)`. -/
private theorem finset_sum_pair_1d_le
    {D0 D1 μ c R_ref ξ0 ξ1 : ℝ}
    (hD0 : 0 < D0) (hD1 : 0 < D1) (hc : 0 < c) (hR : 0 < R_ref)
    (S : Finset (ℤ × ℤ)) :
    (∑ p ∈ S, Real.exp (-c * (D0 * ((p.1 : ℝ) + μ * (p.2 : ℝ) + ξ0) ^ 2 +
                              D1 * ((p.2 : ℝ) + ξ1) ^ 2) / R_ref))
      ≤ theta3 (c * D0 / R_ref) * theta3 (c * D1 / R_ref) := by
  let S1 : Finset ℤ := S.image Prod.snd
  let S0 : Finset ℤ := S.image Prod.fst
  have hsub : S ⊆ S0 ×ˢ S1 := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  have hle_prod :
      (∑ p ∈ S, Real.exp (-c * (D0 * ((p.1 : ℝ) + μ * (p.2 : ℝ) + ξ0) ^ 2 +
                                D1 * ((p.2 : ℝ) + ξ1) ^ 2) / R_ref)) ≤
      ∑ t1 ∈ S1, Real.exp (-(c * D1 / R_ref) * ((t1 : ℝ) + ξ1) ^ 2) *
        ∑ t0 ∈ S0, Real.exp (-(c * D0 / R_ref) * ((t0 : ℝ) + (μ * (t1 : ℝ) + ξ0)) ^ 2) := by
    calc (∑ p ∈ S, Real.exp (-c * (D0 * ((p.1 : ℝ) + μ * (p.2 : ℝ) + ξ0) ^ 2 +
                                   D1 * ((p.2 : ℝ) + ξ1) ^ 2) / R_ref))
        ≤ ∑ p ∈ S0 ×ˢ S1, Real.exp (-c * (D0 * ((p.1 : ℝ) + μ * (p.2 : ℝ) + ξ0) ^ 2 +
                                          D1 * ((p.2 : ℝ) + ξ1) ^ 2) / R_ref) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
      _ = ∑ t0 ∈ S0, ∑ t1 ∈ S1, Real.exp (-c * (D0 * ((t0 : ℝ) + μ * (t1 : ℝ) + ξ0) ^ 2 +
                                                 D1 * ((t1 : ℝ) + ξ1) ^ 2) / R_ref) :=
          Finset.sum_product _ _ _
      _ = ∑ t1 ∈ S1, ∑ t0 ∈ S0, Real.exp (-c * (D0 * ((t0 : ℝ) + μ * (t1 : ℝ) + ξ0) ^ 2 +
                                                 D1 * ((t1 : ℝ) + ξ1) ^ 2) / R_ref) :=
          Finset.sum_comm
      _ = ∑ t1 ∈ S1, Real.exp (-(c * D1 / R_ref) * ((t1 : ℝ) + ξ1) ^ 2) *
            ∑ t0 ∈ S0, Real.exp (-(c * D0 / R_ref) * ((t0 : ℝ) + (μ * (t1 : ℝ) + ξ0)) ^ 2) := by
          refine Finset.sum_congr rfl fun t1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t0 _ => ?_
          rw [← Real.exp_add]
          congr 1; ring
  have hinner : ∀ t1 ∈ S1,
      (∑ t0 ∈ S0, Real.exp (-(c * D0 / R_ref) * ((t0 : ℝ) + (μ * (t1 : ℝ) + ξ0)) ^ 2)) ≤
      theta3 (c * D0 / R_ref) := fun t1 _ =>
    finset_sum_exp_neg_sq_le_theta3 (div_pos (mul_pos hc hD0) hR) (μ * (t1 : ℝ) + ξ0) S0
  have houter := finset_sum_exp_neg_sq_le_theta3 (div_pos (mul_pos hc hD1) hR) ξ1 S1
  calc (∑ p ∈ S, Real.exp (-c * (D0 * ((p.1 : ℝ) + μ * (p.2 : ℝ) + ξ0) ^ 2 +
                                 D1 * ((p.2 : ℝ) + ξ1) ^ 2) / R_ref))
      ≤ ∑ t1 ∈ S1, Real.exp (-(c * D1 / R_ref) * ((t1 : ℝ) + ξ1) ^ 2) *
          ∑ t0 ∈ S0, Real.exp (-(c * D0 / R_ref) * ((t0 : ℝ) + (μ * (t1 : ℝ) + ξ0)) ^ 2) := hle_prod
    _ ≤ ∑ t1 ∈ S1, Real.exp (-(c * D1 / R_ref) * ((t1 : ℝ) + ξ1) ^ 2) * theta3 (c * D0 / R_ref) :=
        Finset.sum_le_sum fun t1 ht1 => mul_le_mul_of_nonneg_left (hinner t1 ht1) (Real.exp_pos _).le
    _ = (∑ t1 ∈ S1, Real.exp (-(c * D1 / R_ref) * ((t1 : ℝ) + ξ1) ^ 2)) * theta3 (c * D0 / R_ref) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ theta3 (c * D1 / R_ref) * theta3 (c * D0 / R_ref) :=
        mul_le_mul_of_nonneg_right houter (theta3_pos (div_pos (mul_pos hc hD0) hR)).le
    _ = theta3 (c * D0 / R_ref) * theta3 (c * D1 / R_ref) := mul_comm _ _

/-- **Unconditional 2-Case LLL Pair Bound** combining `ExactD2.exact_rm_d2` (when `D0 / D1 ≥ (1000/945)²`)
    with 1D `theta3` (when `D1 > (945/1000)² D0`). -/
theorem lll_pair_finset_sum_le_uncond
    {D0 D1 μ c R_ref g0 g1 ξ0 ξ1 : ℝ}
    (hD0 : g0 * R_ref ≤ D0) (hD1 : g1 * R_ref ≤ D1)
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hc : 0 < c) (hR : 0 < R_ref)
    (hmu : |μ| ≤ 502 / 1000)
    (hlov : (945 / 1000) * D0 ≤ μ ^ 2 * D0 + D1)
    (halpha : D0 ≤ (144 / 100) * D1)
    (S : Finset (ℤ × ℤ)) :
    (∑ p ∈ S, Real.exp (-c * (D0 * ((p.1 : ℝ) + μ * (p.2 : ℝ) + ξ0) ^ 2 +
                              D1 * ((p.2 : ℝ) + ξ1) ^ 2) / R_ref))
      ≤ max ((theta3 (c * Real.sqrt (g0 * g1))) ^ 2)
            (theta3 (c * g0) * theta3 (c * (((945 : ℝ) / 1000) ^ 2 * g0))) := by
  have hD0_pos : 0 < D0 := lt_of_lt_of_le (mul_pos hg0 hR) hD0
  have hD1_pos : 0 < D1 := lt_of_lt_of_le (mul_pos hg1 hR) hD1
  by_cases hratio : ((1000 : ℝ) / 945) ^ 2 * D1 ≤ D0
  · have hrm := lll_pair_finset_sum_le_exact_d2 (ξ0 := ξ0) (ξ1 := ξ1) hD0_pos hD1_pos hc hR hmu hlov halpha hratio S
    have hsqrt_le : Real.sqrt (g0 * g1) * R_ref ≤ Real.sqrt (D0 * D1) := by
      rw [← Real.sqrt_sq hR.le, ← Real.sqrt_mul (mul_pos hg0 hg1).le]
      apply Real.sqrt_le_sqrt
      have hmul := mul_le_mul hD0 hD1 (mul_pos hg1 hR).le hD0_pos.le
      linarith
    have harg_le : c * Real.sqrt (g0 * g1) ≤ c * Real.sqrt (D0 * D1) / R_ref := by
      rw [le_div_iff₀ hR]
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le hc.le
      linarith
    have hth_le : theta3 (c * Real.sqrt (D0 * D1) / R_ref) ≤ theta3 (c * Real.sqrt (g0 * g1)) :=
      theta3_antitone (mul_pos hc (Real.sqrt_pos.mpr (mul_pos hg0 hg1))) harg_le
    have hsq_le : (theta3 (c * Real.sqrt (D0 * D1) / R_ref)) ^ 2 ≤ (theta3 (c * Real.sqrt (g0 * g1))) ^ 2 :=
      pow_le_pow_left₀ (theta3_pos (div_pos (mul_pos hc (Real.sqrt_pos.mpr (mul_pos hD0_pos hD1_pos))) hR)).le hth_le 2
    exact (hrm.trans hsq_le).trans (le_max_left _ _)
  · have hratio' : D0 < ((1000 : ℝ) / 945) ^ 2 * D1 := lt_of_not_ge hratio
    have hD1_lb : ((945 : ℝ) / 1000) ^ 2 * g0 * R_ref ≤ D1 := by
      have h1 : ((945 : ℝ) / 1000) ^ 2 * D0 ≤ D1 := by
        have h2 := mul_le_mul_of_nonneg_left hratio'.le (by positivity : (0 : ℝ) ≤ ((945 : ℝ) / 1000) ^ 2)
        have hcancel : ((945 : ℝ) / 1000) ^ 2 * (((1000 : ℝ) / 945) ^ 2 * D1) = D1 := by ring
        linarith
      have h2 : ((945 : ℝ) / 1000) ^ 2 * (g0 * R_ref) ≤ ((945 : ℝ) / 1000) ^ 2 * D0 :=
        mul_le_mul_of_nonneg_left hD0 (by positivity)
      linarith
    have h1d := finset_sum_pair_1d_le (μ := μ) (ξ0 := ξ0) (ξ1 := ξ1) hD0_pos hD1_pos hc hR S
    have harg0 : c * g0 ≤ c * D0 / R_ref := by
      rw [le_div_iff₀ hR]; nlinarith
    have harg1 : c * (((945 : ℝ) / 1000) ^ 2 * g0) ≤ c * D1 / R_ref := by
      rw [le_div_iff₀ hR]; nlinarith
    have hth0 : theta3 (c * D0 / R_ref) ≤ theta3 (c * g0) :=
      theta3_antitone (mul_pos hc hg0) harg0
    have hth1 : theta3 (c * D1 / R_ref) ≤ theta3 (c * (((945 : ℝ) / 1000) ^ 2 * g0)) :=
      theta3_antitone (mul_pos hc (mul_pos (by positivity) hg0)) harg1
    have hprod : theta3 (c * D0 / R_ref) * theta3 (c * D1 / R_ref) ≤
        theta3 (c * g0) * theta3 (c * (((945 : ℝ) / 1000) ^ 2 * g0)) :=
      mul_le_mul hth0 hth1 (theta3_pos (div_pos (mul_pos hc hD1_pos) hR)).le (theta3_pos (mul_pos hc hg0)).le
    exact (h1d.trans hprod).trans (le_max_right _ _)

/-- **Clean Geometric-Mean Sharp Reverse Minkowski Pair Bound**:
    whenever the target lower bounds satisfy `g1 ≤ (945/1000)^4 * g0` (e.g. EVERY pure-LLL pair
    `g1 = (200/287) g0 ≈ 0.6969 g0 < 0.7975 g0` and EVERY steep Level-3 pair), the second branch
    is strictly dominated by `θ_3(c √(g0 g1))²`, yielding the single-term sharp Reverse Minkowski bound! -/
theorem lll_pair_finset_sum_le_geom_mean
    {D0 D1 μ c R_ref g0 g1 ξ0 ξ1 : ℝ}
    (hD0 : g0 * R_ref ≤ D0) (hD1 : g1 * R_ref ≤ D1)
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hc : 0 < c) (hR : 0 < R_ref)
    (hmu : |μ| ≤ 502 / 1000)
    (hlov : (945 / 1000) * D0 ≤ μ ^ 2 * D0 + D1)
    (halpha : D0 ≤ (144 / 100) * D1)
    (hsteep : g1 ≤ ((945 : ℝ) / 1000) ^ 4 * g0)
    (S : Finset (ℤ × ℤ)) :
    (∑ p ∈ S, Real.exp (-c * (D0 * ((p.1 : ℝ) + μ * (p.2 : ℝ) + ξ0) ^ 2 +
                              D1 * ((p.2 : ℝ) + ξ1) ^ 2) / R_ref))
      ≤ (theta3 (c * Real.sqrt (g0 * g1))) ^ 2 := by
  have huncond := lll_pair_finset_sum_le_uncond (ξ0 := ξ0) (ξ1 := ξ1) hD0 hD1 hg0 hg1 hc hR hmu hlov halpha S
  have hgm_pos : 0 < Real.sqrt (g0 * g1) := Real.sqrt_pos.mpr (mul_pos hg0 hg1)
  have hgm_le_mid : Real.sqrt (g0 * g1) ≤ ((945 : ℝ) / 1000) ^ 2 * g0 := by
    have hsq : g0 * g1 ≤ (((945 : ℝ) / 1000) ^ 2 * g0) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsteep hg0.le
      have h2 : (((945 : ℝ) / 1000) ^ 2 * g0) ^ 2 = g0 * (((945 : ℝ) / 1000) ^ 4 * g0) := by ring
      linarith
    calc Real.sqrt (g0 * g1)
        ≤ Real.sqrt ((((945 : ℝ) / 1000) ^ 2 * g0) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ((945 : ℝ) / 1000) ^ 2 * g0 := Real.sqrt_sq (by positivity)
  have hmid_le_g0 : ((945 : ℝ) / 1000) ^ 2 * g0 ≤ g0 := by nlinarith
  have hth0 : theta3 (c * g0) ≤ theta3 (c * Real.sqrt (g0 * g1)) :=
    theta3_antitone (mul_pos hc hgm_pos) (mul_le_mul_of_nonneg_left (hgm_le_mid.trans hmid_le_g0) hc.le)
  have hth1 : theta3 (c * (((945 : ℝ) / 1000) ^ 2 * g0)) ≤ theta3 (c * Real.sqrt (g0 * g1)) :=
    theta3_antitone (mul_pos hc hgm_pos) (mul_le_mul_of_nonneg_left hgm_le_mid hc.le)
  have hprod_le : theta3 (c * g0) * theta3 (c * (((945 : ℝ) / 1000) ^ 2 * g0)) ≤
      (theta3 (c * Real.sqrt (g0 * g1))) ^ 2 := by
    calc theta3 (c * g0) * theta3 (c * (((945 : ℝ) / 1000) ^ 2 * g0))
        ≤ theta3 (c * Real.sqrt (g0 * g1)) * theta3 (c * Real.sqrt (g0 * g1)) :=
          mul_le_mul hth0 hth1
            (theta3_pos (mul_pos hc (mul_pos (by positivity) hg0))).le
            (theta3_pos (mul_pos hc hgm_pos)).le
      _ = (theta3 (c * Real.sqrt (g0 * g1))) ^ 2 := (sq _).symm
  exact huncond.trans (max_le le_rfl hprod_le)

end ReverseMinkowski.EnumPairBridge
