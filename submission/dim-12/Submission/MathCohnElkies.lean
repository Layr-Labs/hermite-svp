import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Submission.MathLLLSteps

namespace HermiteSVP.LLL12

open Real Complex MeasureTheory Filter Set

noncomputable section

-- ============================================================================
-- 1. Shifted 1D Gaussian Summability & Uniform Bounds
-- ============================================================================

private theorem int_sq_ge_natAbs (n : ℤ) : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h1 : n.natAbs ≤ n.natAbs * n.natAbs := Nat.le_mul_self n.natAbs
  have h2 : (n : ℝ) ^ 2 = ((n.natAbs * n.natAbs : ℕ) : ℝ) := by
    rw [← sq_abs]
    have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [habs]; push_cast; ring
  rw [h2]; exact_mod_cast h1

private theorem summable_int_exp_neg_natAbs {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n.natAbs : ℝ))) := by
  have hr : 0 ≤ Real.exp (-c) ∧ Real.exp (-c) < 1 := ⟨le_of_lt (Real.exp_pos _), Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hnat : Summable (fun m : ℕ => Real.exp (-c) ^ m) := summable_geometric_of_lt_one hr.1 hr.2
  have h1 : Summable (fun m : ℕ => Real.exp (-c * (m : ℝ))) := by
    refine hnat.congr (fun m => ?_)
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨h1.congr (fun m => by simp), h1.congr (fun m => by simp)⟩

theorem summable_int_exp_neg_sq {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable (fun n : ℤ => Real.exp (-c * ((n : ℝ) - a) ^ 2)) := by
  have hdom : Summable (fun n : ℤ => Real.exp (c * a ^ 2) * Real.exp (-(c / 2) * (n.natAbs : ℝ))) :=
    (summable_int_exp_neg_natAbs (by linarith : 0 < c / 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => le_of_lt (Real.exp_pos _)) (fun n => ?_) hdom
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : ((n : ℝ) - a) ^ 2 ≥ (n : ℝ) ^ 2 / 2 - a ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 2 * a)]
  have hna := int_sq_ge_natAbs n
  nlinarith

theorem tsum_int_exp_neg_sq_uniform {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : ℝ, ∑' n : ℤ, Real.exp (-c * ((n : ℝ) - a) ^ 2) ≤ M := by
  let g : ℤ → ℝ := fun n => Real.exp c * Real.exp (-(c / 2) * (n.natAbs : ℝ))
  have hg : Summable g := (summable_int_exp_neg_natAbs (by linarith : 0 < c / 2)).mul_left _
  refine ⟨∑' n : ℤ, g n, ?_, fun a => ?_⟩
  · have h0 : 0 < g 0 := by positivity
    exact lt_of_lt_of_le h0 (hg.le_tsum 0 (fun _ _ => by dsimp [g]; positivity))
  · let k : ℤ := ⌊a⌋
    let b : ℝ := a - (k : ℝ)
    have hb0 : 0 ≤ b := sub_nonneg.mpr (Int.floor_le a)
    have hb1 : b < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one a)
    have hshift : (∑' n : ℤ, Real.exp (-c * ((n : ℝ) - a) ^ 2)) =
        ∑' n : ℤ, Real.exp (-c * ((n : ℝ) - b) ^ 2) := by
      have heq := (Equiv.addRight k).tsum_eq (fun n : ℤ => Real.exp (-c * ((n : ℝ) - a) ^ 2))
      rw [← heq]
      apply tsum_congr; intro n; congr 1
      change -c * (((n + k : ℤ) : ℝ) - a) ^ 2 = -c * ((n : ℝ) - (a - (k : ℝ))) ^ 2
      push_cast; ring
    rw [hshift]
    apply (summable_int_exp_neg_sq hc b).tsum_le_tsum _ hg
    intro n
    dsimp only [g]; rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : ((n : ℝ) - b) ^ 2 ≥ (n : ℝ) ^ 2 / 2 - b ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 2 * b)]
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    have hna := int_sq_ge_natAbs n
    nlinarith

theorem real_pow_mul_exp_neg_le (m : ℕ) {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    x ^ m * Real.exp (-c * x) ≤ ((2 * (m : ℝ) + 1) / c) ^ m * Real.exp (-(c / 2) * x) := by
  have h1 : x ^ m * Real.exp (-(c / 2) * x) ≤ ((2 * (m : ℝ) + 1) / c) ^ m := by
    cases m with
    | zero =>
      simp only [pow_zero, one_mul]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    | succ m =>
      have hm_pos : (0 : ℝ) < (2 * ((m + 1 : ℕ) : ℝ) + 1) := by positivity
      set M : ℝ := (2 * ((m + 1 : ℕ) : ℝ) + 1)
      have hu : c * x / (2 * ((m + 1 : ℕ) : ℝ)) ≤ Real.exp (c * x / (2 * ((m + 1 : ℕ) : ℝ))) :=
        le_trans (by linarith) (Real.add_one_le_exp _)
      have hpow : (c * x / (2 * ((m + 1 : ℕ) : ℝ))) ^ (m + 1) ≤ Real.exp (c * x / (2 * ((m + 1 : ℕ) : ℝ))) ^ (m + 1) :=
        pow_le_pow_left₀ (by positivity) hu (m + 1)
      rw [← Real.exp_nat_mul] at hpow
      have hexp_eq : ((m + 1 : ℕ) : ℝ) * (c * x / (2 * ((m + 1 : ℕ) : ℝ))) = (c / 2) * x := by
        field_simp [show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      rw [hexp_eq] at hpow
      have h2 : x ^ (m + 1) * Real.exp (-(c / 2) * x) ≤ (2 * ((m + 1 : ℕ) : ℝ) / c) ^ (m + 1) := by
        rw [show -(c / 2) * x = -((c / 2) * x) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have h3 : x ^ (m + 1) = (2 * ((m + 1 : ℕ) : ℝ) / c) ^ (m + 1) * (c * x / (2 * ((m + 1 : ℕ) : ℝ))) ^ (m + 1) := by
          rw [← mul_pow]; congr 1; field_simp [ne_of_gt hc, show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        rw [h3]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      exact h2.trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) (le_of_lt hc)) _)
  calc x ^ m * Real.exp (-c * x)
      = (x ^ m * Real.exp (-(c / 2) * x)) * Real.exp (-(c / 2) * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ ((2 * (m : ℝ) + 1) / c) ^ m * Real.exp (-(c / 2) * x) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))

private def finSuccEquiv (k : Nat) : ℤ × (Fin k → ℤ) ≃ (Fin (k + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by ext <;> simp
  right_inv f := by ext i; refine Fin.cases ?_ ?_ i <;> simp

@[simp] private theorem finSuccEquiv_zero {k : Nat} (z0 : ℤ) (z' : Fin k → ℤ) :
    finSuccEquiv k (z0, z') 0 = z0 := rfl

@[simp] private theorem finSuccEquiv_succ {k : Nat} (z0 : ℤ) (z' : Fin k → ℤ) (i : Fin k) :
    finSuccEquiv k (z0, z') i.succ = z' i := rfl

private def finSuccEquivSwap (k : Nat) : (Fin k → ℤ) × ℤ ≃ (Fin (k + 1) → ℤ) where
  toFun p := Fin.cons p.2 p.1
  invFun f := (fun i => f i.succ, f 0)
  left_inv p := by ext <;> simp
  right_inv f := by ext i; refine Fin.cases ?_ ?_ i <;> simp

@[simp] private theorem finSuccEquivSwap_zero {k : Nat} (z' : Fin k → ℤ) (z0 : ℤ) :
    finSuccEquivSwap k (z', z0) 0 = z0 := rfl

@[simp] private theorem finSuccEquivSwap_succ {k : Nat} (z' : Fin k → ℤ) (z0 : ℤ) (i : Fin k) :
    finSuccEquivSwap k (z', z0) i.succ = z' i := rfl

private theorem norm_cexp_real_add_I_real (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) + Complex.I * (b : ℂ))‖ = Real.exp a := by
  rw [Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
  ring_nf

-- ============================================================================
-- 2. Upper-Triangular Positive-Diagonal Matrices (`UT k`) & Theta Identity
-- ============================================================================

inductive UT : Nat → Type
  | nil : UT 0
  | cons {k : Nat} (r0 : ℝ) (hr0 : 0 < r0) (u : Fin k → ℝ) (rest : UT k) : UT (k + 1)

def UT.det : ∀ {k : Nat}, UT k → ℝ
  | _, .nil => 1
  | _, .cons r0 _ _ rest => r0 * rest.det

theorem UT.det_pos : ∀ {k : Nat} (R : UT k), 0 < R.det
  | _, .nil => one_pos
  | _, .cons _ hr0 _ rest => mul_pos hr0 (rest.det_pos)

def UT.primalNormSq : ∀ {k : Nat}, UT k → (Fin k → ℝ) → ℝ
  | _, .nil, _ => 0
  | _, .cons r0 _ u rest, z =>
      (r0 * z 0 + ∑ i : Fin _, u i * z i.succ) ^ 2 + rest.primalNormSq (fun i => z i.succ)

def UT.dualNormSq : ∀ {k : Nat}, UT k → (Fin k → ℝ) → ℝ
  | _, .nil, _ => 0
  | _, .cons r0 _ u rest, v =>
      (v 0 / r0) ^ 2 + rest.dualNormSq (fun i => v i.succ - (v 0 / r0) * u i)

theorem UT.primalNormSq_nonneg : ∀ {k : Nat} (R : UT k) (z : Fin k → ℝ), 0 ≤ R.primalNormSq z
  | _, .nil, _ => le_rfl
  | _, .cons _ _ _ rest, _ => add_nonneg (sq_nonneg _) (rest.primalNormSq_nonneg _)

theorem UT.dualNormSq_nonneg : ∀ {k : Nat} (R : UT k) (v : Fin k → ℝ), 0 ≤ R.dualNormSq v
  | _, .nil, _ => le_rfl
  | _, .cons _ _ _ rest, _ => add_nonneg (sq_nonneg _) (rest.dualNormSq_nonneg _)

theorem UT.primalNormSq_zero : ∀ {k : Nat} (R : UT k), R.primalNormSq 0 = 0
  | _, .nil => rfl
  | _, .cons _ _ _ rest => by
      simp only [UT.primalNormSq, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      exact rest.primalNormSq_zero

theorem UT.dualNormSq_zero : ∀ {k : Nat} (R : UT k), R.dualNormSq 0 = 0
  | _, .nil => rfl
  | _, .cons _ _ _ rest => by
      simp only [UT.dualNormSq, Pi.zero_apply, zero_div, zero_mul, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      exact rest.dualNormSq_zero

def UT.scale (s : ℝ) (hs : 0 < s) : ∀ {k : Nat}, UT k → UT k
  | _, .nil => .nil
  | _, .cons r0 hr0 u rest => .cons (s * r0) (mul_pos hs hr0) (fun i => s * u i) (rest.scale s hs)

theorem UT.det_scale (s : ℝ) (hs : 0 < s) : ∀ {k : Nat} (R : UT k), (R.scale s hs).det = s ^ k * R.det
  | _, .nil => by simp [UT.scale, UT.det]
  | _, .cons r0 _ u rest => by simp [UT.scale, UT.det, rest.det_scale s hs, pow_succ']; ring

theorem UT.primalNormSq_scale (s : ℝ) (hs : 0 < s) :
    ∀ {k : Nat} (R : UT k) (z : Fin k → ℝ), (R.scale s hs).primalNormSq z = s ^ 2 * R.primalNormSq z
  | _, .nil, _ => by simp [UT.scale, UT.primalNormSq]
  | _, .cons r0 _ u rest, z => by
      simp only [UT.scale, UT.primalNormSq, rest.primalNormSq_scale s hs]
      have hsum : ∑ i : Fin _, s * u i * z i.succ = s * ∑ i : Fin _, u i * z i.succ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum]; ring

/-- Uniform summability of shifted `primalNormSq` Gaussian over `Fin k → ℤ`. -/
theorem UT.summable_primal : ∀ {k : Nat} (R : UT k) {c : ℝ} (_ : 0 < c),
    (∀ shift : Fin k → ℝ, Summable (fun z : Fin k → ℤ => Real.exp (-c * R.primalNormSq (fun i => (z i : ℝ) + shift i)))) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ shift : Fin k → ℝ,
      ∑' z : Fin k → ℤ, Real.exp (-c * R.primalNormSq (fun i => (z i : ℝ) + shift i)) ≤ M
  | _, .nil, c, _ => by
      refine ⟨fun _ => (hasSum_fintype _).summable, 1, one_pos, fun _ => ?_⟩
      simp [UT.primalNormSq]
  | k + 1, .cons r0 hr0 u rest, c, hc => by
      obtain ⟨hrest_sum, Mrest, hMrest_pos, hrest_bd⟩ := rest.summable_primal hc
      have hcr : 0 < c * r0 ^ 2 := mul_pos hc (sq_pos_of_pos hr0)
      obtain ⟨M0, hM0_pos, h0_bd⟩ := tsum_int_exp_neg_sq_uniform hcr
      let es := finSuccEquivSwap k
      have hterm : ∀ (shift : Fin (k + 1) → ℝ) (z' : Fin k → ℤ) (z0 : ℤ),
          Real.exp (-c * (UT.cons r0 hr0 u rest).primalNormSq (fun i => (es (z', z0) i : ℝ) + shift i)) =
          Real.exp (-(c * r0 ^ 2) * ((z0 : ℝ) - (-shift 0 - (∑ i : Fin k, u i * ((z' i : ℝ) + shift i.succ)) / r0)) ^ 2) *
          Real.exp (-c * rest.primalNormSq (fun i => (z' i : ℝ) + shift i.succ)) := by
        intro shift z' z0
        have h0 : es (z', z0) 0 = z0 := rfl
        have hs : ∀ i : Fin k, es (z', z0) i.succ = z' i := fun _ => rfl
        simp only [UT.primalNormSq, h0, hs, ← Real.exp_add]
        congr 1; field_simp [ne_of_gt hr0]; ring
      have hsum_all : ∀ shift : Fin (k + 1) → ℝ,
          Summable (fun p : (Fin k → ℤ) × ℤ =>
            Real.exp (-c * (UT.cons r0 hr0 u rest).primalNormSq (fun i => (es p i : ℝ) + shift i))) := by
        intro shift
        rw [summable_prod_of_nonneg (fun _ => le_of_lt (Real.exp_pos _))]
        constructor
        · intro z'
          have : (fun z0 : ℤ => Real.exp (-c * (UT.cons r0 hr0 u rest).primalNormSq (fun i => (es (z', z0) i : ℝ) + shift i))) =
              fun z0 : ℤ => Real.exp (-(c * r0 ^ 2) * ((z0 : ℝ) - (-shift 0 - (∑ i : Fin k, u i * ((z' i : ℝ) + shift i.succ)) / r0)) ^ 2) *
                Real.exp (-c * rest.primalNormSq (fun i => (z' i : ℝ) + shift i.succ)) :=
            funext (fun z0 => hterm shift z' z0)
          rw [this]
          exact (summable_int_exp_neg_sq hcr _).mul_right _
        · refine Summable.of_nonneg_of_le (fun z' => tsum_nonneg (fun _ => le_of_lt (Real.exp_pos _)))
            (fun z' => ?_) ((hrest_sum (fun i => shift i.succ)).mul_left M0)
          simp_rw [hterm shift z', tsum_mul_right]
          exact mul_le_mul_of_nonneg_right (h0_bd _) (le_of_lt (Real.exp_pos _))
      refine ⟨fun shift => (es.summable_iff).mp (hsum_all shift), M0 * Mrest, mul_pos hM0_pos hMrest_pos, fun shift => ?_⟩
      rw [← es.tsum_eq, (hsum_all shift).tsum_prod]
      calc ∑' z' : Fin k → ℤ, ∑' z0 : ℤ,
              Real.exp (-c * (UT.cons r0 hr0 u rest).primalNormSq (fun i => (es (z', z0) i : ℝ) + shift i))
          ≤ ∑' z' : Fin k → ℤ, M0 * Real.exp (-c * rest.primalNormSq (fun i => (z' i : ℝ) + shift i.succ)) := by
            apply (summable_prod_of_nonneg (fun _ => le_of_lt (Real.exp_pos _))).mp (hsum_all shift) |>.2.tsum_le_tsum
            · intro z'; simp_rw [hterm shift z', tsum_mul_right]
              exact mul_le_mul_of_nonneg_right (h0_bd _) (le_of_lt (Real.exp_pos _))
            · exact (hrest_sum (fun i => shift i.succ)).mul_left M0
        _ = M0 * ∑' z' : Fin k → ℤ, Real.exp (-c * rest.primalNormSq (fun i => (z' i : ℝ) + shift i.succ)) := tsum_mul_left
        _ ≤ M0 * Mrest := mul_le_mul_of_nonneg_left (hrest_bd _) (le_of_lt hM0_pos)

/-- Uniform summability of shifted `dualNormSq` Gaussian over `Fin k → ℤ`. -/
theorem UT.summable_dual : ∀ {k : Nat} (R : UT k) {c : ℝ} (_ : 0 < c),
    (∀ shift : Fin k → ℝ, Summable (fun w : Fin k → ℤ => Real.exp (-c * R.dualNormSq (fun i => (w i : ℝ) - shift i)))) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ shift : Fin k → ℝ,
      ∑' w : Fin k → ℤ, Real.exp (-c * R.dualNormSq (fun i => (w i : ℝ) - shift i)) ≤ M
  | _, .nil, c, _ => by
      refine ⟨fun _ => (hasSum_fintype _).summable, 1, one_pos, fun _ => ?_⟩
      simp [UT.dualNormSq]
  | k + 1, .cons r0 hr0 u rest, c, hc => by
      obtain ⟨hrest_sum, Mrest, hMrest_pos, hrest_bd⟩ := rest.summable_dual hc
      have hcr : 0 < c / r0 ^ 2 := div_pos hc (sq_pos_of_pos hr0)
      obtain ⟨M0, hM0_pos, h0_bd⟩ := tsum_int_exp_neg_sq_uniform hcr
      let e := finSuccEquiv k
      have hterm : ∀ (shift : Fin (k + 1) → ℝ) (w0 : ℤ) (w' : Fin k → ℤ),
          Real.exp (-c * (UT.cons r0 hr0 u rest).dualNormSq (fun i => (e (w0, w') i : ℝ) - shift i)) =
          Real.exp (-(c / r0 ^ 2) * ((w0 : ℝ) - shift 0) ^ 2) *
          Real.exp (-c * rest.dualNormSq (fun i => (w' i : ℝ) - (shift i.succ + (((w0 : ℝ) - shift 0) / r0) * u i))) := by
        intro shift w0 w'
        have h0 : e (w0, w') 0 = w0 := by simp [e]
        have hs : ∀ i : Fin k, e (w0, w') i.succ = w' i := fun i => by simp [e]
        simp only [UT.dualNormSq, h0, hs, ← Real.exp_add]
        congr 1
        have hsub : (fun i : Fin k => ((w' i : ℝ) - shift i.succ) - (((w0 : ℝ) - shift 0) / r0) * u i) =
            (fun i : Fin k => (w' i : ℝ) - (shift i.succ + (((w0 : ℝ) - shift 0) / r0) * u i)) := by
          funext i; ring
        rw [hsub]; field_simp [ne_of_gt hr0]; ring
      have hsum_all : ∀ shift : Fin (k + 1) → ℝ,
          Summable (fun p : ℤ × (Fin k → ℤ) =>
            Real.exp (-c * (UT.cons r0 hr0 u rest).dualNormSq (fun i => (e p i : ℝ) - shift i))) := by
        intro shift
        rw [summable_prod_of_nonneg (fun _ => le_of_lt (Real.exp_pos _))]
        constructor
        · intro w0
          simp_rw [hterm shift w0]
          exact (hrest_sum _).mul_left _
        · refine Summable.of_nonneg_of_le (fun w0 => tsum_nonneg (fun _ => le_of_lt (Real.exp_pos _)))
            (fun w0 => ?_) ((summable_int_exp_neg_sq hcr (shift 0)).mul_right Mrest)
          simp_rw [hterm shift w0, tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (hrest_bd _) (le_of_lt (Real.exp_pos _))
      refine ⟨fun shift => (e.summable_iff).mp (hsum_all shift), M0 * Mrest, mul_pos hM0_pos hMrest_pos, fun shift => ?_⟩
      rw [← e.tsum_eq, (hsum_all shift).tsum_prod]
      calc ∑' w0 : ℤ, ∑' w' : Fin k → ℤ,
              Real.exp (-c * (UT.cons r0 hr0 u rest).dualNormSq (fun i => (e (w0, w') i : ℝ) - shift i))
          ≤ ∑' w0 : ℤ, Real.exp (-(c / r0 ^ 2) * ((w0 : ℝ) - shift 0) ^ 2) * Mrest := by
            apply (summable_prod_of_nonneg (fun _ => le_of_lt (Real.exp_pos _))).mp (hsum_all shift) |>.2.tsum_le_tsum
            · intro w0; simp_rw [hterm shift w0, tsum_mul_left]
              exact mul_le_mul_of_nonneg_left (hrest_bd _) (le_of_lt (Real.exp_pos _))
            · exact (summable_int_exp_neg_sq hcr (shift 0)).mul_right Mrest
        _ = (∑' w0 : ℤ, Real.exp (-(c / r0 ^ 2) * ((w0 : ℝ) - shift 0) ^ 2)) * Mrest := tsum_mul_right
        _ ≤ M0 * Mrest := mul_le_mul_of_nonneg_right (h0_bd _) (le_of_lt hMrest_pos)

private theorem theta_1d_algebra (t r0 cR xi0 w0 : ℂ) (ht : t ≠ 0) (hr0 : r0 ≠ 0) :
    (-(Real.pi : ℂ) * t * cR ^ 2 + -(Real.pi : ℂ) / (t * r0 ^ 2) * (w0 + Complex.I * (-t * r0 * cR + Complex.I * xi0)) ^ 2) =
    -(Real.pi : ℂ) / t * ((w0 - xi0) / r0) ^ 2 + 2 * (Real.pi : ℂ) * Complex.I * ((w0 - xi0) / r0 * cR) := by
  have h1 : w0 + Complex.I * (-t * r0 * cR + Complex.I * xi0) = (w0 - xi0) - Complex.I * (t * r0 * cR) := by
    linear_combination xi0 * Complex.I_sq
  rw [h1]
  have hsq : ((w0 - xi0) - Complex.I * (t * r0 * cR)) ^ 2 =
      (w0 - xi0) ^ 2 - 2 * Complex.I * (t * r0 * cR) * (w0 - xi0) - (t * r0 * cR) ^ 2 := by
    linear_combination (t * r0 * cR) ^ 2 * Complex.I_sq
  rw [hsq]
  field_simp [ht, hr0]
  ring

/-- Exact `k`-dimensional complex-phase Gaussian theta transformation identity! -/
theorem UT.theta_eq_complex : ∀ {k : Nat} (R : UT k) {t : ℝ} (_ : 0 < t) (ξ : Fin k → ℝ),
    (∑' z : Fin k → ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (R.primalNormSq (fun i => (z i : ℝ)) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin k, (ξ i : ℂ) * (z i : ℂ)))) =
    (1 / ((t : ℂ) ^ ((k : ℂ) / 2)) / (R.det : ℂ)) *
      ∑' w : Fin k → ℤ, Complex.exp (-(Real.pi : ℂ) / (t : ℂ) * (R.dualNormSq (fun i => (w i : ℝ) - ξ i) : ℂ))
  | _, .nil, t, ht, _ => by
      simp [UT.primalNormSq, UT.dualNormSq, UT.det]
  | k + 1, .cons r0 hr0 u rest, t, ht, ξ => by
      let e := finSuccEquiv k
      let es := finSuccEquivSwap k
      -- Rewrite LHS as double sum over z' : Fin k → ℤ (outer) and z0 : ℤ (inner)
      have hLHS_sum : Summable (fun p : (Fin k → ℤ) × ℤ =>
          Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * ((UT.cons r0 hr0 u rest).primalNormSq (fun i => (es p i : ℝ)) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (k + 1), (ξ i : ℂ) * (es p i : ℂ)))) := by
        apply Summable.of_norm
        have hpt : 0 < Real.pi * t := mul_pos Real.pi_pos ht
        have hbase : Summable (fun z : Fin (k + 1) → ℤ =>
            Real.exp (-(Real.pi * t) * (UT.cons r0 hr0 u rest).primalNormSq (fun i => (z i : ℝ)))) := by
          have h := ((UT.cons r0 hr0 u rest).summable_primal hpt).1 0
          refine h.congr (fun z => by simp)
        have hcomp : Summable (fun p : (Fin k → ℤ) × ℤ =>
            Real.exp (-(Real.pi * t) * (UT.cons r0 hr0 u rest).primalNormSq (fun i => (es p i : ℝ)))) :=
          es.summable_iff.mpr hbase
        refine hcomp.congr (fun p => ?_)
        have harg : -(Real.pi : ℂ) * (t : ℂ) * ((UT.cons r0 hr0 u rest).primalNormSq (fun i => (es p i : ℝ)) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (k + 1), (ξ i : ℂ) * (es p i : ℂ)) =
            ((-(Real.pi * t) * (UT.cons r0 hr0 u rest).primalNormSq (fun i => (es p i : ℝ)) : ℝ) : ℂ) +
            Complex.I * ((2 * Real.pi * ∑ i : Fin (k + 1), ξ i * (es p i : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, norm_cexp_real_add_I_real]
      rw [← es.tsum_eq, hLHS_sum.tsum_prod]
      -- Evaluate inner sum over z0 : ℤ via `Complex.tsum_exp_neg_quadratic`!
      have ha_re : 0 < ((t : ℂ) * (r0 : ℂ) ^ 2).re := by
        have : ((t : ℂ) * (r0 : ℂ) ^ 2) = ((t * r0 ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]; exact mul_pos ht (sq_pos_of_pos hr0)
      have hinner : ∀ z' : Fin k → ℤ,
          (∑' z0 : ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * ((UT.cons r0 hr0 u rest).primalNormSq (fun i => (es (z', z0) i : ℝ)) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (k + 1), (ξ i : ℂ) * (es (z', z0) i : ℂ)))) =
          (1 / ((t : ℂ) ^ (1 / 2 : ℂ)) / (r0 : ℂ)) *
            ∑' w0 : ℤ, Complex.exp (-(Real.pi : ℂ) / (t : ℂ) * ((((w0 : ℝ) - ξ 0) / r0) ^ 2 : ℝ)) *
              Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (rest.primalNormSq (fun i => (z' i : ℝ)) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin k, (((ξ i.succ + (((w0 : ℝ) - ξ 0) / r0) * u i) : ℝ) : ℂ) * (z' i : ℂ))) := by
        intro z'
        set cR : ℝ := ∑ i : Fin k, u i * (z' i : ℝ)
        set restE : ℂ := -(Real.pi : ℂ) * (t : ℂ) * (rest.primalNormSq (fun i => (z' i : ℝ)) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin k, (ξ i.succ : ℂ) * (z' i : ℂ))
        have hstep1 : ∀ z0 : ℤ,
            Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * ((UT.cons r0 hr0 u rest).primalNormSq (fun i => (es (z', z0) i : ℝ)) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin (k + 1), (ξ i : ℂ) * (es (z', z0) i : ℂ))) =
            Complex.exp (restE - (Real.pi : ℂ) * (t : ℂ) * (cR : ℂ) ^ 2) *
              Complex.exp (-(Real.pi : ℂ) * ((t : ℂ) * (r0 : ℂ) ^ 2) * (z0 : ℂ) ^ 2 +
                2 * (Real.pi : ℂ) * (-(t : ℂ) * (r0 : ℂ) * (cR : ℂ) + Complex.I * (ξ 0 : ℂ)) * (z0 : ℂ)) := by
          intro z0
          rw [← Complex.exp_add]
          congr 1
          have h0 : es (z', z0) 0 = z0 := rfl
          have hs : ∀ i : Fin k, es (z', z0) i.succ = z' i := fun _ => rfl
          rw [Fin.sum_univ_succ]
          simp only [UT.primalNormSq, h0, hs, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_sum]
          dsimp only [restE, cR]
          push_cast; ring
        simp_rw [hstep1, tsum_mul_left]
        rw [Complex.tsum_exp_neg_quadratic ha_re (-(t : ℂ) * (r0 : ℂ) * (cR : ℂ) + Complex.I * (ξ 0 : ℂ))]
        have hpow : ((t : ℂ) * (r0 : ℂ) ^ 2) ^ (1 / 2 : ℂ) = (t : ℂ) ^ (1 / 2 : ℂ) * (r0 : ℂ) := by
          have h1 : ((t : ℂ) * (r0 : ℂ) ^ 2) = (((t * r0 ^ 2 : ℝ) : ℂ)) := by push_cast; ring
          have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [h1, hhalf, ← Complex.ofReal_cpow (le_of_lt (mul_pos ht (sq_pos_of_pos hr0))),
              Real.mul_rpow (le_of_lt ht) (sq_nonneg r0),
              show (r0 ^ 2) ^ (1 / 2 : ℝ) = r0 by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (le_of_lt hr0)],
              Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht)]
        rw [hpow, div_mul_eq_div_div]
        have hpull : ∀ (a b : ℂ) (f : ℤ → ℂ), a * (b * ∑' n : ℤ, f n) = b * ∑' n : ℤ, a * f n :=
          fun a b f => by rw [mul_left_comm, tsum_mul_left]
        rw [hpull]
        refine congrArg ((1 / (t : ℂ) ^ (1 / 2 : ℂ) / (r0 : ℂ)) * ·) (tsum_congr fun w0 => ?_)
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        dsimp only [restE, cR]
        have hsum_u : ∑ i : Fin k, (((ξ i.succ + (((w0 : ℝ) - ξ 0) / r0) * u i) : ℝ) : ℂ) * (z' i : ℂ) =
            (∑ i : Fin k, (ξ i.succ : ℂ) * (z' i : ℂ)) +
            ((((w0 : ℂ) - (ξ 0 : ℂ)) / (r0 : ℂ)) * (cR : ℂ)) := by
          dsimp only [cR]; push_cast
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hsum_u]
        have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
        have hrne : (r0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
        have halg := theta_1d_algebra (t : ℂ) (r0 : ℂ) (cR : ℂ) (ξ 0 : ℂ) (w0 : ℂ) htne hrne
        have hcast : ((((w0 : ℝ) - ξ 0) / r0) ^ 2 : ℝ) = (((w0 : ℂ) - (ξ 0 : ℂ)) / (r0 : ℂ)) ^ 2 := by push_cast; rfl
        rw [hcast]
        linear_combination halg
      simp_rw [hinner, tsum_mul_left]
      -- Swap sums over z' and w0!
      have hswap_sum : Summable (fun p : (Fin k → ℤ) × ℤ =>
          Complex.exp (-(Real.pi : ℂ) / (t : ℂ) * ((((p.2 : ℝ) - ξ 0) / r0) ^ 2 : ℝ)) *
            Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (rest.primalNormSq (fun i => (p.1 i : ℝ)) : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin k, (((ξ i.succ + (((p.2 : ℝ) - ξ 0) / r0) * u i) : ℝ) : ℂ) * (p.1 i : ℂ)))) := by
        apply Summable.of_norm
        have h1 : Summable (fun z' : Fin k → ℤ => Real.exp (-(Real.pi * t) * rest.primalNormSq (fun i => (z' i : ℝ)))) :=
          ((rest.summable_primal (mul_pos Real.pi_pos ht)).1 0).congr (fun _ => by simp)
        have h2 : Summable (fun w0 : ℤ => Real.exp (-(Real.pi / t / r0 ^ 2) * ((w0 : ℝ) - ξ 0) ^ 2)) :=
          summable_int_exp_neg_sq (div_pos (div_pos Real.pi_pos ht) (sq_pos_of_pos hr0)) (ξ 0)
        refine (h1.mul_of_nonneg h2 (fun _ => le_of_lt (Real.exp_pos _)) (fun _ => le_of_lt (Real.exp_pos _))).congr (fun p => ?_)
        have harg1 : -(Real.pi : ℂ) / (t : ℂ) * ((((p.2 : ℝ) - ξ 0) / r0) ^ 2 : ℝ) =
            ((-(Real.pi / t / r0 ^ 2) * ((p.2 : ℝ) - ξ 0) ^ 2 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt ht), Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)]; ring
        have harg2 : -(Real.pi : ℂ) * (t : ℂ) * (rest.primalNormSq (fun i => (p.1 i : ℝ)) : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin k, (((ξ i.succ + (((p.2 : ℝ) - ξ 0) / r0) * u i) : ℝ) : ℂ) * (p.1 i : ℂ)) =
            ((-(Real.pi * t) * rest.primalNormSq (fun i => (p.1 i : ℝ)) : ℝ) : ℂ) +
            Complex.I * ((2 * Real.pi * ∑ i : Fin k, (ξ i.succ + (((p.2 : ℝ) - ξ 0) / r0) * u i) * (p.1 i : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [norm_mul, harg1, harg2, norm_cexp_real_add_I_real, norm_cexp_real_add_I_real, mul_comm]
      have hcomm_eq :
          (∑' (z' : Fin k → ℤ) (w0 : ℤ),
            Complex.exp (-(Real.pi : ℂ) / (t : ℂ) * ((((w0 : ℝ) - ξ 0) / r0) ^ 2 : ℝ)) *
              Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (rest.primalNormSq (fun i => (z' i : ℝ)) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin k, (((ξ i.succ + (((w0 : ℝ) - ξ 0) / r0) * u i) : ℝ) : ℂ) * (z' i : ℂ)))) =
          (∑' (w0 : ℤ) (z' : Fin k → ℤ),
            Complex.exp (-(Real.pi : ℂ) / (t : ℂ) * ((((w0 : ℝ) - ξ 0) / r0) ^ 2 : ℝ)) *
              Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (rest.primalNormSq (fun i => (z' i : ℝ)) : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin k, (((ξ i.succ + (((w0 : ℝ) - ξ 0) / r0) * u i) : ℝ) : ℂ) * (z' i : ℂ)))) := by
        rw [← hswap_sum.tsum_prod, ← (Equiv.prodComm ℤ (Fin k → ℤ)).tsum_eq]
        exact ((Equiv.prodComm ℤ (Fin k → ℤ)).summable_iff.mpr hswap_sum).tsum_prod
      rw [hcomm_eq]
      -- Pull out w0 factor and apply IH to rest!
      simp_rw [tsum_mul_left, rest.theta_eq_complex ht]
      -- Simplify RHS factor and recombine double sum into `Fin (k + 1) → ℤ`
      have hfac : (1 / (t : ℂ) ^ (1 / 2 : ℂ) / (r0 : ℂ)) * (1 / (t : ℂ) ^ ((k : ℂ) / 2) / (rest.det : ℂ)) =
          1 / (t : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2) / ((UT.cons r0 hr0 u rest).det : ℂ) := by
        simp only [UT.det, Complex.ofReal_mul]
        have hcp : (t : ℂ) ^ (1 / 2 : ℂ) * (t : ℂ) ^ ((k : ℂ) / 2) = (t : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2) := by
          rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))]
          congr 1; push_cast; ring
        rw [← hcp]; field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hr0), Complex.ofReal_ne_zero.mpr (ne_of_gt rest.det_pos)]
      have hrecomb : ∀ w0 : ℤ,
          Complex.exp (-(Real.pi : ℂ) / (t : ℂ) * ((((w0 : ℝ) - ξ 0) / r0) ^ 2 : ℝ)) *
            ((1 / (t : ℂ) ^ ((k : ℂ) / 2) / (rest.det : ℂ)) *
              ∑' w' : Fin k → ℤ, Complex.exp (-(Real.pi : ℂ) / (t : ℂ) *
                (rest.dualNormSq (fun i => (w' i : ℝ) - (ξ i.succ + (((w0 : ℝ) - ξ 0) / r0) * u i)) : ℂ))) =
          (1 / (t : ℂ) ^ ((k : ℂ) / 2) / (rest.det : ℂ)) *
            ∑' w' : Fin k → ℤ, Complex.exp (-(Real.pi : ℂ) / (t : ℂ) *
              ((UT.cons r0 hr0 u rest).dualNormSq (fun i => (e (w0, w') i : ℝ) - ξ i) : ℂ)) := by
        intro w0
        rw [mul_left_comm, ← tsum_mul_left]
        refine congrArg ((1 / (t : ℂ) ^ ((k : ℂ) / 2) / (rest.det : ℂ)) * ·) (tsum_congr fun w' => ?_)
        rw [← Complex.exp_add]
        congr 1
        have h0 : e (w0, w') 0 = w0 := by simp [e]
        have hs : ∀ i : Fin k, e (w0, w') i.succ = w' i := fun i => by simp [e]
        simp only [UT.dualNormSq, h0, hs]
        have hsub : (fun i : Fin k => ((w' i : ℝ) - ξ i.succ) - (((w0 : ℝ) - ξ 0) / r0) * u i) =
            (fun i : Fin k => (w' i : ℝ) - (ξ i.succ + (((w0 : ℝ) - ξ 0) / r0) * u i)) := by
          funext i; ring
        rw [hsub]; push_cast; ring
      simp_rw [hrecomb, tsum_mul_left, ← mul_assoc, hfac]
      congr 1
      have hRHS_sum : Summable (fun p : ℤ × (Fin k → ℤ) =>
          Complex.exp (-(Real.pi : ℂ) / (t : ℂ) *
            ((UT.cons r0 hr0 u rest).dualNormSq (fun i => (e p i : ℝ) - ξ i) : ℂ))) := by
        apply Summable.of_norm
        have hbase := ((UT.cons r0 hr0 u rest).summable_dual (div_pos Real.pi_pos ht)).1 ξ
        refine (e.summable_iff.mpr hbase).congr (fun p => ?_)
        have harg : -(Real.pi : ℂ) / (t : ℂ) *
            ((UT.cons r0 hr0 u rest).dualNormSq (fun i => (e p i : ℝ) - ξ i) : ℂ) =
            ((-(Real.pi / t) * (UT.cons r0 hr0 u rest).dualNormSq (fun i => (e p i : ℝ) - ξ i) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, norm_cexp_real_add_I_real]; rfl
      rw [← e.tsum_eq, hRHS_sum.tsum_prod]

/-- Real-valued lattice Gaussian theta transformation identity at `ξ = 0`. -/
theorem UT.theta_eq_real {k : Nat} (R : UT k) {t : ℝ} (ht : 0 < t) :
    (∑' z : Fin k → ℤ, Real.exp (-t * (Real.pi * R.primalNormSq (fun i => (z i : ℝ))))) =
    (1 / R.det) * ∑' w : Fin k → ℤ, t ^ (-(k : ℝ) / 2) * Real.exp (-(Real.pi * R.dualNormSq (fun i => (w i : ℝ))) / t) := by
  have hC := R.theta_eq_complex ht 0
  have hL : (∑' z : Fin k → ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (R.primalNormSq (fun i => (z i : ℝ)) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin k, (((0 : Fin k → ℝ) i : ℝ) : ℂ) * (z i : ℂ)))) =
      ∑' z : Fin k → ℤ, ((Real.exp (-t * (Real.pi * R.primalNormSq (fun i => (z i : ℝ)))) : ℝ) : ℂ) := by
    apply tsum_congr; intro z
    rw [Complex.ofReal_exp]
    congr 1; simp; ring
  have hR : (1 / ((t : ℂ) ^ ((k : ℂ) / 2)) / (R.det : ℂ)) *
      (∑' w : Fin k → ℤ, Complex.exp (-(Real.pi : ℂ) / (t : ℂ) * (R.dualNormSq (fun i => (w i : ℝ) - (0 : Fin k → ℝ) i) : ℂ))) =
      ((1 / R.det : ℝ) : ℂ) * ∑' w : Fin k → ℤ, ((t ^ (-(k : ℝ) / 2) * Real.exp (-(Real.pi * R.dualNormSq (fun i => (w i : ℝ))) / t) : ℝ) : ℂ) := by
    rw [show (1 / (t : ℂ) ^ ((k : ℂ) / 2) / (R.det : ℂ)) = ((1 / R.det : ℝ) : ℂ) * (1 / (t : ℂ) ^ ((k : ℂ) / 2)) by
      push_cast; ring]
    rw [mul_assoc, ← tsum_mul_left]
    congr 1; apply tsum_congr; intro w
    have hpow : (1 / (t : ℂ) ^ ((k : ℂ) / 2)) = ((t ^ (-(k : ℝ) / 2) : ℝ) : ℂ) := by
      rw [neg_div, Real.rpow_neg (le_of_lt ht), ← one_div, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_cpow (le_of_lt ht)]
      push_cast; rfl
    rw [hpow, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2; simp; ring
  rw [hL, hR, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, ← Complex.ofReal_mul] at hC
  exact Complex.ofReal_inj.mp hC

end
end HermiteSVP.LLL12
