import Submission.MathCohnElkies

namespace HermiteSVP.LLL12

open Real MeasureTheory Filter Set

noncomputable section

-- ============================================================================
-- 1. Term-by-Term Differentiation of `UT.theta_eq_real` (`dualCoeff k m b`)
-- ============================================================================

def dualCoeff (k : Nat) : Nat → Nat → ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => dualCoeff k m 0 * ((k : ℚ) / 2 + (m : ℚ))
  | m + 1, b + 1 => dualCoeff k m (b + 1) * ((k : ℚ) / 2 + (m : ℚ) + ((b + 1 : Nat) : ℚ)) - dualCoeff k m b

theorem dualCoeff_gt (k : Nat) : ∀ (m b : Nat), m < b → dualCoeff k m b = 0
  | 0, b + 1, _ => rfl
  | m + 1, b + 1, h => by
      simp only [dualCoeff, dualCoeff_gt k m (b + 1) (by omega), dualCoeff_gt k m b (by omega)]
      ring

def evalDual (k m : Nat) (t u : ℝ) : ℝ :=
  ∑ b ∈ Finset.range (m + 1),
    (dualCoeff k m b : ℝ) * t ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) * u ^ b * Real.exp (-u / t)

theorem evalDual_zero (k : Nat) (t u : ℝ) :
    evalDual k 0 t u = t ^ (-(k : ℝ) / 2) * Real.exp (-u / t) := by
  simp [evalDual, dualCoeff]

private theorem hasDerivAt_dual_term (k m b : Nat) (c : ℝ) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt
      (fun x : ℝ => c * x ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) * u ^ b * Real.exp (-u / x))
      (-(c * ((k : ℝ) / 2 + (m : ℝ) + (b : ℝ)) * t ^ (-(k : ℝ) / 2 - ((m + 1 + b : Nat) : ℝ)) * u ^ b * Real.exp (-u / t) +
         (-c) * t ^ (-(k : ℝ) / 2 - ((m + 1 + (b + 1) : Nat) : ℝ)) * u ^ (b + 1) * Real.exp (-u / t))) t := by
  have htne : t ≠ 0 := ne_of_gt ht
  have hd1 : HasDerivAt (fun x : ℝ => x ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)))
      ((-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) * t ^ ((-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl htne)
  have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-u / x))
      (Real.exp (-u / t) * (u / t ^ 2)) t := by
    have hdiv : HasDerivAt (fun x : ℝ => -u / x) (u / t ^ 2) t := by
      have := (hasDerivAt_inv htne).const_mul (-u)
      convert this using 1
      · funext x; rw [div_eq_mul_inv]
      · field_simp [htne]
    simpa [mul_comm] using hdiv.exp
  have hprod := (hd1.const_mul c |>.mul_const (u ^ b)).mul hd2
  refine hprod.congr_deriv ?_
  have hexp1 : (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) - 1 = -(k : ℝ) / 2 - ((m + 1 + b : Nat) : ℝ) := by
    push_cast; ring
  have hexp2 : t ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) * (u / t ^ 2) =
      t ^ (-(k : ℝ) / 2 - ((m + 1 + (b + 1) : Nat) : ℝ)) * u := by
    have ht2 : t ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) / t ^ 2 =
        t ^ (-(k : ℝ) / 2 - ((m + 1 + (b + 1) : Nat) : ℝ)) := by
      rw [show (t ^ 2 : ℝ) = t ^ ((2 : ℝ)) by norm_cast, ← Real.rpow_sub ht]
      congr 1; push_cast; ring
    rw [mul_div_assoc', mul_comm _ u, mul_div_assoc, ht2, mul_comm]
  rw [hexp1]
  have hterm2 : c * t ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) * u ^ b * (Real.exp (-u / t) * (u / t ^ 2)) =
      c * t ^ (-(k : ℝ) / 2 - ((m + 1 + (b + 1) : Nat) : ℝ)) * u ^ (b + 1) * Real.exp (-u / t) := by
    calc c * t ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) * u ^ b * (Real.exp (-u / t) * (u / t ^ 2))
        = c * (t ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) * (u / t ^ 2)) * u ^ b * Real.exp (-u / t) := by ring
      _ = c * (t ^ (-(k : ℝ) / 2 - ((m + 1 + (b + 1) : Nat) : ℝ)) * u) * u ^ b * Real.exp (-u / t) := by rw [hexp2]
      _ = c * t ^ (-(k : ℝ) / 2 - ((m + 1 + (b + 1) : Nat) : ℝ)) * u ^ (b + 1) * Real.exp (-u / t) := by rw [pow_succ]; ring
  rw [hterm2]; push_cast; ring

theorem hasDerivAt_evalDual (k m : Nat) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (fun x : ℝ => evalDual k m x u) (-evalDual k (m + 1) t u) t := by
  have hsum : HasDerivAt (fun x : ℝ => evalDual k m x u)
      (∑ b ∈ Finset.range (m + 1),
        -(((dualCoeff k m b : ℝ) * ((k : ℝ) / 2 + (m : ℝ) + (b : ℝ)) *
            t ^ (-(k : ℝ) / 2 - ((m + 1 + b : Nat) : ℝ)) * u ^ b * Real.exp (-u / t) +
          (-(dualCoeff k m b : ℝ)) *
            t ^ (-(k : ℝ) / 2 - ((m + 1 + (b + 1) : Nat) : ℝ)) * u ^ (b + 1) * Real.exp (-u / t)))) t := by
    unfold evalDual
    exact HasDerivAt.fun_sum (fun b _ => hasDerivAt_dual_term k m b (dualCoeff k m b : ℝ) ht u)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
  congr 1
  unfold evalDual
  have hpart1 : ∑ b ∈ Finset.range (m + 1),
      (dualCoeff k m b : ℝ) * ((k : ℝ) / 2 + (m : ℝ) + (b : ℝ)) *
        t ^ (-(k : ℝ) / 2 - ((m + 1 + b : Nat) : ℝ)) * u ^ b * Real.exp (-u / t) =
      (dualCoeff k (m + 1) 0 : ℝ) * t ^ (-(k : ℝ) / 2 - ((m + 1 + 0 : Nat) : ℝ)) * u ^ 0 * Real.exp (-u / t) +
      ∑ b ∈ Finset.range m,
        (dualCoeff k m (b + 1) : ℝ) * ((k : ℝ) / 2 + (m : ℝ) + ((b + 1 : Nat) : ℝ)) *
          t ^ (-(k : ℝ) / 2 - ((m + 1 + (b + 1) : Nat) : ℝ)) * u ^ (b + 1) * Real.exp (-u / t) := by
    rw [Finset.sum_range_succ', add_comm]
    congr 1; simp [dualCoeff]
  have hpart2 : ∑ b ∈ Finset.range (m + 1),
      (-(dualCoeff k m b : ℝ)) *
        t ^ (-(k : ℝ) / 2 - ((m + 1 + (b + 1) : Nat) : ℝ)) * u ^ (b + 1) * Real.exp (-u / t) =
      (∑ b ∈ Finset.range m,
        (-(dualCoeff k m b : ℝ)) *
          t ^ (-(k : ℝ) / 2 - ((m + 1 + (b + 1) : Nat) : ℝ)) * u ^ (b + 1) * Real.exp (-u / t)) +
      (-(dualCoeff k m m : ℝ)) *
        t ^ (-(k : ℝ) / 2 - ((m + 1 + (m + 1) : Nat) : ℝ)) * u ^ (m + 1) * Real.exp (-u / t) :=
    Finset.sum_range_succ _ m
  rw [hpart1, hpart2, Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m]
  have htop : (dualCoeff k (m + 1) (m + 1) : ℝ) = -(dualCoeff k m m : ℝ) := by
    simp only [dualCoeff, dualCoeff_gt k m (m + 1) (by omega), zero_mul, zero_sub, Rat.cast_neg]
  rw [htop]
  have hmid : ∑ x ∈ Finset.range m,
      (dualCoeff k (m + 1) (x + 1) : ℝ) * t ^ (-(k : ℝ) / 2 - ((m + 1 + (x + 1) : Nat) : ℝ)) * u ^ (x + 1) * Real.exp (-u / t) =
      (∑ b ∈ Finset.range m,
        (dualCoeff k m (b + 1) : ℝ) * ((k : ℝ) / 2 + (m : ℝ) + ((b + 1 : Nat) : ℝ)) *
          t ^ (-(k : ℝ) / 2 - ((m + 1 + (b + 1) : Nat) : ℝ)) * u ^ (b + 1) * Real.exp (-u / t)) +
      (∑ b ∈ Finset.range m,
        (-(dualCoeff k m b : ℝ)) *
          t ^ (-(k : ℝ) / 2 - ((m + 1 + (b + 1) : Nat) : ℝ)) * u ^ (b + 1) * Real.exp (-u / t)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    simp only [dualCoeff, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
    ring
  rw [hmid]; ring

theorem evalDual_bound (k m : Nat) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 2, ∀ u : ℝ, 0 ≤ u →
      |evalDual k m t u| ≤ C * Real.exp (-(1 / 4 : ℝ) * u) := by
  -- For each `b ≤ m`: `t ^ (-k/2 - (m+b)) ≤ 2 ^ (k + m + b)` on `t ∈ (1/2, 2)`,
  -- and `u ^ b * exp (-u / t) ≤ u ^ b * exp (-u / 2) ≤ ((2*b + 1) / (1/2))^b * exp (-u / 4)`!
  let Cb : Nat → ℝ := fun b =>
    |(dualCoeff k m b : ℝ)| * (2 : ℝ) ^ (k + m + b) * ((2 * (b : ℝ) + 1) / (1 / 2 : ℝ)) ^ b
  refine ⟨(∑ b ∈ Finset.range (m + 1), Cb b) + 1, by
    have hnn : 0 ≤ ∑ b ∈ Finset.range (m + 1), Cb b := Finset.sum_nonneg (fun b _ => by dsimp [Cb]; positivity)
    linarith, fun t ht u hu => ?_⟩
  have ht_pos : 0 < t := by linarith [ht.1]
  have h1 : |evalDual k m t u| ≤ ∑ b ∈ Finset.range (m + 1),
      |(dualCoeff k m b : ℝ) * t ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) * u ^ b * Real.exp (-u / t)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ b ∈ Finset.range (m + 1),
      |(dualCoeff k m b : ℝ) * t ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) * u ^ b * Real.exp (-u / t)| ≤
      ∑ b ∈ Finset.range (m + 1), Cb b * Real.exp (-(1 / 4 : ℝ) * u) := by
    apply Finset.sum_le_sum; intro b _
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _),
        abs_of_nonneg (pow_nonneg hu b), abs_of_pos (Real.exp_pos _)]
    have htp : t ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) ≤ (2 : ℝ) ^ (k + m + b) := by
      have hexp_neg : -(k : ℝ) / 2 - ((m + b : Nat) : ℝ) ≤ 0 := by
        have : (0 : ℝ) ≤ (k : ℝ) / 2 + ((m + b : Nat) : ℝ) := by positivity
        linarith
      have ht_ge : (1 / 2 : ℝ) ≤ t := le_of_lt ht.1
      calc t ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ))
          ≤ (1 / 2 : ℝ) ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) ht_ge hexp_neg
        _ = (2 : ℝ) ^ ((k : ℝ) / 2 + ((m + b : Nat) : ℝ)) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (((k + m + b : Nat) : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num); push_cast; linarith
        _ = (2 : ℝ) ^ (k + m + b) := Real.rpow_natCast 2 _
    have hexp_u : Real.exp (-u / t) ≤ Real.exp (-(1 / 2 : ℝ) * u) := by
      apply Real.exp_le_exp.mpr
      have ht2 : t ≤ 2 := le_of_lt ht.2
      have hdiv : u / 2 ≤ u / t := div_le_div_of_nonneg_left hu ht_pos ht2
      have h1 : -u / t = -(u / t) := neg_div t u
      have h2 : -(1 / 2 : ℝ) * u = -(u / 2) := by ring
      linarith
    have hu_bd : u ^ b * Real.exp (-(1 / 2 : ℝ) * u) ≤
        ((2 * (b : ℝ) + 1) / (1 / 2 : ℝ)) ^ b * Real.exp (-(1 / 4 : ℝ) * u) := by
      have h := real_pow_mul_exp_neg_le b (by norm_num : (0 : ℝ) < 1 / 2) hu
      rwa [show -((1 / 2 : ℝ) / 2) = -(1 / 4 : ℝ) by norm_num] at h
    dsimp only [Cb]
    calc |(dualCoeff k m b : ℝ)| * t ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) * u ^ b * Real.exp (-u / t)
        ≤ |(dualCoeff k m b : ℝ)| * (2 : ℝ) ^ (k + m + b) * (u ^ b * Real.exp (-(1 / 2 : ℝ) * u)) := by
          have hA : 0 ≤ |(dualCoeff k m b : ℝ)| := abs_nonneg _
          have hB : 0 ≤ u ^ b := pow_nonneg hu b
          have hC : 0 ≤ Real.exp (-u / t) := le_of_lt (Real.exp_pos _)
          calc |(dualCoeff k m b : ℝ)| * t ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) * u ^ b * Real.exp (-u / t)
              = |(dualCoeff k m b : ℝ)| * t ^ (-(k : ℝ) / 2 - ((m + b : Nat) : ℝ)) * (u ^ b * Real.exp (-u / t)) := by ring
            _ ≤ |(dualCoeff k m b : ℝ)| * (2 : ℝ) ^ (k + m + b) * (u ^ b * Real.exp (-(1 / 2 : ℝ) * u)) := by
              apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left htp hA
              · exact mul_le_mul_of_nonneg_left hexp_u hB
              · positivity
              · positivity
      _ ≤ |(dualCoeff k m b : ℝ)| * (2 : ℝ) ^ (k + m + b) * (((2 * (b : ℝ) + 1) / (1 / 2 : ℝ)) ^ b * Real.exp (-(1 / 4 : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left hu_bd (by positivity)
      _ = _ := by ring
  rw [← Finset.sum_mul] at h2
  have h3 : (∑ b ∈ Finset.range (m + 1), Cb b) * Real.exp (-(1 / 4 : ℝ) * u) ≤
      ((∑ b ∈ Finset.range (m + 1), Cb b) + 1) * Real.exp (-(1 / 4 : ℝ) * u) :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
  exact (h1.trans h2).trans h3

theorem UT.summable_primal_pow {k : Nat} (R : UT k) (m : Nat) {c : ℝ} (hc : 0 < c) :
    Summable (fun z : Fin k → ℤ =>
      (Real.pi * R.primalNormSq (fun i => (z i : ℝ))) ^ m * Real.exp (-c * (Real.pi * R.primalNormSq (fun i => (z i : ℝ))))) := by
  have hdom := (R.summable_primal (mul_pos (by linarith : 0 < c / 2) Real.pi_pos)).1 0
  have hdom2 : Summable (fun z : Fin k → ℤ =>
      ((2 * (m : ℝ) + 1) / c) ^ m * Real.exp (-(c / 2) * (Real.pi * R.primalNormSq (fun i => (z i : ℝ))))) := by
    refine (hdom.mul_left (((2 * (m : ℝ) + 1) / c) ^ m)).congr (fun z => ?_)
    simp only [Pi.zero_apply, add_zero]; congr 2; ring
  refine Summable.of_nonneg_of_le (fun z => mul_nonneg (pow_nonneg (mul_nonneg (le_of_lt Real.pi_pos) (R.primalNormSq_nonneg _)) m)
    (le_of_lt (Real.exp_pos _))) (fun z => real_pow_mul_exp_neg_le m hc (mul_nonneg (le_of_lt Real.pi_pos) (R.primalNormSq_nonneg _))) hdom2

theorem UT.summable_evalDual {k : Nat} (R : UT k) (m : Nat) {t : ℝ} (ht : t ∈ Set.Ioo (1 / 2 : ℝ) 2) :
    Summable (fun w : Fin k → ℤ => evalDual k m t (Real.pi * R.dualNormSq (fun i => (w i : ℝ)))) := by
  obtain ⟨C, _, hC⟩ := evalDual_bound k m
  have hdom := (R.summable_dual (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) Real.pi_pos)).1 0
  have hdom2 : Summable (fun w : Fin k → ℤ => C * Real.exp (-(1 / 4 : ℝ) * (Real.pi * R.dualNormSq (fun i => (w i : ℝ))))) := by
    refine (hdom.mul_left C).congr (fun w => ?_)
    simp only [Pi.zero_apply, sub_zero]; congr 2; ring
  refine Summable.of_norm_bounded hdom2 (fun w => ?_)
  rw [Real.norm_eq_abs]
  exact hC t ht _ (mul_nonneg (le_of_lt Real.pi_pos) (R.dualNormSq_nonneg _))

/-- Exact `m`-th derivative of the lattice Gaussian theta identity on `(1/2, 2)`. -/
theorem UT.theta_deriv {k : Nat} (R : UT k) : ∀ (m : Nat) {t : ℝ}, t ∈ Set.Ioo (1 / 2 : ℝ) 2 →
    (∑' z : Fin k → ℤ, (Real.pi * R.primalNormSq (fun i => (z i : ℝ))) ^ m *
      Real.exp (-t * (Real.pi * R.primalNormSq (fun i => (z i : ℝ))))) =
    (1 / R.det) * ∑' w : Fin k → ℤ, evalDual k m t (Real.pi * R.dualNormSq (fun i => (w i : ℝ)))
  | 0, t, ht => by
      simp only [pow_zero, one_mul, evalDual_zero]
      exact R.theta_eq_real (by linarith [ht.1])
  | m + 1, t, ht => by
      have hI_open : IsOpen (Set.Ioo (1 / 2 : ℝ) 2) := isOpen_Ioo
      have hI_conn : IsPreconnected (Set.Ioo (1 / 2 : ℝ) 2) := isPreconnected_Ioo
      have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 2 := by constructor <;> norm_num
      -- 1. Derivative of LHS
      let fL : (Fin k → ℤ) → ℝ → ℝ := fun z x =>
        (Real.pi * R.primalNormSq (fun i => (z i : ℝ))) ^ m *
          Real.exp (-x * (Real.pi * R.primalNormSq (fun i => (z i : ℝ))))
      let fL' : (Fin k → ℤ) → ℝ → ℝ := fun z x =>
        -((Real.pi * R.primalNormSq (fun i => (z i : ℝ))) ^ (m + 1) *
          Real.exp (-x * (Real.pi * R.primalNormSq (fun i => (z i : ℝ)))))
      have hL_deriv : HasDerivAt (fun x => ∑' z : Fin k → ℤ, fL z x) (∑' z : Fin k → ℤ, fL' z t) t := by
        let uL : (Fin k → ℤ) → ℝ := fun z =>
          (Real.pi * R.primalNormSq (fun i => (z i : ℝ))) ^ (m + 1) *
            Real.exp (-(1 / 2 : ℝ) * (Real.pi * R.primalNormSq (fun i => (z i : ℝ))))
        apply hasDerivAt_tsum_of_isPreconnected (u := uL) (t := Set.Ioo (1 / 2 : ℝ) 2) (y₀ := 1)
        · exact R.summable_primal_pow (m + 1) (by norm_num)
        · exact hI_open
        · exact hI_conn
        · intro z y _
          set s : ℝ := Real.pi * R.primalNormSq (fun i => (z i : ℝ))
          have hlin : HasDerivAt (fun x : ℝ => -x * s) (-s) y := by
            simpa using ((hasDerivAt_id y).neg.mul_const s)
          have h1 := hlin.exp.const_mul (s ^ m)
          refine h1.congr_deriv ?_
          dsimp only [fL', s]; rw [pow_succ]; ring
        · intro z y hy
          dsimp only [fL', uL]
          rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (le_of_lt Real.pi_pos) (R.primalNormSq_nonneg _)) _)
            (le_of_lt (Real.exp_pos _)))]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (pow_nonneg (mul_nonneg (le_of_lt Real.pi_pos) (R.primalNormSq_nonneg _)) _)
          have hs_nn : 0 ≤ Real.pi * R.primalNormSq (fun i => (z i : ℝ)) := mul_nonneg (le_of_lt Real.pi_pos) (R.primalNormSq_nonneg _)
          nlinarith [hy.1]
        · exact h1_mem
        · exact R.summable_primal_pow m one_pos
        · exact ht
      -- 2. Derivative of RHS
      let fR : (Fin k → ℤ) → ℝ → ℝ := fun w x => evalDual k m x (Real.pi * R.dualNormSq (fun i => (w i : ℝ)))
      let fR' : (Fin k → ℤ) → ℝ → ℝ := fun w x => -evalDual k (m + 1) x (Real.pi * R.dualNormSq (fun i => (w i : ℝ)))
      have hR_deriv : HasDerivAt (fun x => (1 / R.det) * ∑' w : Fin k → ℤ, fR w x)
          ((1 / R.det) * ∑' w : Fin k → ℤ, fR' w t) t := by
        obtain ⟨C, _, hC⟩ := evalDual_bound k (m + 1)
        let uR : (Fin k → ℤ) → ℝ := fun w => C * Real.exp (-(1 / 4 : ℝ) * (Real.pi * R.dualNormSq (fun i => (w i : ℝ))))
        have huR : Summable uR := by
          have hdom := (R.summable_dual (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) Real.pi_pos)).1 0
          refine (hdom.mul_left C).congr (fun w => ?_)
          simp only [uR, Pi.zero_apply, sub_zero]; congr 2; ring
        have hsum_d : HasDerivAt (fun x => ∑' w : Fin k → ℤ, fR w x) (∑' w : Fin k → ℤ, fR' w t) t := by
          apply hasDerivAt_tsum_of_isPreconnected (u := uR) (t := Set.Ioo (1 / 2 : ℝ) 2) (y₀ := 1)
          · exact huR
          · exact hI_open
          · exact hI_conn
          · intro w y hy; exact hasDerivAt_evalDual k m (by linarith [hy.1]) _
          · intro w y hy
            dsimp only [fR', uR]
            rw [Real.norm_eq_abs, abs_neg]
            exact hC y hy _ (mul_nonneg (le_of_lt Real.pi_pos) (R.dualNormSq_nonneg _))
          · exact h1_mem
          · exact R.summable_evalDual m h1_mem
          · exact ht
        exact hsum_d.const_mul (1 / R.det)
      -- 3. By IH, LHS = RHS on `(1/2, 2)`, hence their derivatives at `t` are equal!
      have heq_ev : (fun x => ∑' z : Fin k → ℤ, fL z x) =ᶠ[nhds t] (fun x => (1 / R.det) * ∑' w : Fin k → ℤ, fR w x) := by
        filter_upwards [hI_open.mem_nhds ht] with x hx
        exact R.theta_deriv m hx
      have huniq := (hL_deriv.congr_of_eventuallyEq heq_ev.symm).unique hR_deriv
      dsimp only [fL', fR'] at huniq
      rw [tsum_neg, tsum_neg, mul_neg] at huniq
      linarith

-- ============================================================================
-- 2. Polynomial Cohn-Elkies Theorem & `UT.ofGS`
-- ============================================================================

def evalPolyQ (P : List ℚ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range P.length, ((P[m]?.getD 0 : ℚ) : ℝ) * x ^ m

def evalDualPolyQ (k : Nat) (P : List ℚ) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range P.length,
    ((P[m]?.getD 0 : ℚ) : ℝ) * ∑ b ∈ Finset.range (m + 1), (dualCoeff k m b : ℝ) * u ^ b

theorem UT.poly_poisson {k : Nat} (R : UT k) (P : List ℚ) :
    (∑' z : Fin k → ℤ, evalPolyQ P (Real.pi * R.primalNormSq (fun i => (z i : ℝ))) *
      Real.exp (-(Real.pi * R.primalNormSq (fun i => (z i : ℝ))))) =
    (1 / R.det) * ∑' w : Fin k → ℤ, evalDualPolyQ k P (Real.pi * R.dualNormSq (fun i => (w i : ℝ))) *
      Real.exp (-(Real.pi * R.dualNormSq (fun i => (w i : ℝ)))) := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 2 := by constructor <;> norm_num
  have hL : (∑' z : Fin k → ℤ, evalPolyQ P (Real.pi * R.primalNormSq (fun i => (z i : ℝ))) *
      Real.exp (-(Real.pi * R.primalNormSq (fun i => (z i : ℝ))))) =
      ∑ m ∈ Finset.range P.length, ((P[m]?.getD 0 : ℚ) : ℝ) *
        ∑' z : Fin k → ℤ, (Real.pi * R.primalNormSq (fun i => (z i : ℝ))) ^ m *
          Real.exp (-1 * (Real.pi * R.primalNormSq (fun i => (z i : ℝ)))) := by
    have hterm : ∀ z : Fin k → ℤ,
        evalPolyQ P (Real.pi * R.primalNormSq (fun i => (z i : ℝ))) *
          Real.exp (-(Real.pi * R.primalNormSq (fun i => (z i : ℝ)))) =
        ∑ m ∈ Finset.range P.length, ((P[m]?.getD 0 : ℚ) : ℝ) *
          ((Real.pi * R.primalNormSq (fun i => (z i : ℝ))) ^ m *
            Real.exp (-1 * (Real.pi * R.primalNormSq (fun i => (z i : ℝ))))) := by
      intro z; unfold evalPolyQ; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro m _; simp only [neg_one_mul]; ring
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum (fun m _ => (R.summable_primal_pow m one_pos).mul_left _)]
    apply Finset.sum_congr rfl; intro m _; exact tsum_mul_left
  have hR : (∑' w : Fin k → ℤ, evalDualPolyQ k P (Real.pi * R.dualNormSq (fun i => (w i : ℝ))) *
      Real.exp (-(Real.pi * R.dualNormSq (fun i => (w i : ℝ))))) =
      ∑ m ∈ Finset.range P.length, ((P[m]?.getD 0 : ℚ) : ℝ) *
        ∑' w : Fin k → ℤ, evalDual k m 1 (Real.pi * R.dualNormSq (fun i => (w i : ℝ))) := by
    have hterm : ∀ w : Fin k → ℤ,
        evalDualPolyQ k P (Real.pi * R.dualNormSq (fun i => (w i : ℝ))) *
          Real.exp (-(Real.pi * R.dualNormSq (fun i => (w i : ℝ)))) =
        ∑ m ∈ Finset.range P.length, ((P[m]?.getD 0 : ℚ) : ℝ) *
          evalDual k m 1 (Real.pi * R.dualNormSq (fun i => (w i : ℝ))) := by
      intro w; unfold evalDualPolyQ evalDual; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro m _
      rw [mul_assoc, Finset.sum_mul]
      congr 1; apply Finset.sum_congr rfl; intro b _
      simp [Real.one_rpow]
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum (fun m _ => (R.summable_evalDual m h1_mem).mul_left _)]
    apply Finset.sum_congr rfl; intro m _; exact tsum_mul_left
  rw [hL, hR, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  rw [R.theta_deriv m h1_mem]; ring

theorem UT.cohn_elkies_unit {k : Nat} (R : UT k) (hdet1 : R.det = 1)
    (P : List ℚ) (s0 : ℝ)
    (h0 : evalPolyQ P 0 < evalDualPolyQ k P 0)
    (hP : ∀ s : ℝ, s0 ≤ s → evalPolyQ P s ≤ 0)
    (hQ : ∀ u : ℝ, 0 ≤ u → 0 ≤ evalDualPolyQ k P u) :
    ∃ z : Fin k → ℤ, z ≠ 0 ∧ Real.pi * R.primalNormSq (fun i => (z i : ℝ)) < s0 := by
  by_contra hnone
  push_neg at hnone
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 2 := by constructor <;> norm_num
  have hsumL : Summable (fun z : Fin k → ℤ =>
      evalPolyQ P (Real.pi * R.primalNormSq (fun i => (z i : ℝ))) *
        Real.exp (-(Real.pi * R.primalNormSq (fun i => (z i : ℝ))))) := by
    have hterm : (fun z : Fin k → ℤ => evalPolyQ P (Real.pi * R.primalNormSq (fun i => (z i : ℝ))) *
        Real.exp (-(Real.pi * R.primalNormSq (fun i => (z i : ℝ))))) =
        fun z => ∑ m ∈ Finset.range P.length, ((P[m]?.getD 0 : ℚ) : ℝ) *
          ((Real.pi * R.primalNormSq (fun i => (z i : ℝ))) ^ m *
            Real.exp (-1 * (Real.pi * R.primalNormSq (fun i => (z i : ℝ))))) := by
      funext z; unfold evalPolyQ; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro m _; simp only [neg_one_mul]; ring
    rw [hterm]
    exact summable_sum (fun m _ => (R.summable_primal_pow m one_pos).mul_left _)
  have hsumR : Summable (fun w : Fin k → ℤ =>
      evalDualPolyQ k P (Real.pi * R.dualNormSq (fun i => (w i : ℝ))) *
        Real.exp (-(Real.pi * R.dualNormSq (fun i => (w i : ℝ))))) := by
    have hterm : (fun w : Fin k → ℤ => evalDualPolyQ k P (Real.pi * R.dualNormSq (fun i => (w i : ℝ))) *
        Real.exp (-(Real.pi * R.dualNormSq (fun i => (w i : ℝ))))) =
        fun w => ∑ m ∈ Finset.range P.length, ((P[m]?.getD 0 : ℚ) : ℝ) *
          evalDual k m 1 (Real.pi * R.dualNormSq (fun i => (w i : ℝ))) := by
      funext w; unfold evalDualPolyQ evalDual; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro m _
      rw [mul_assoc, Finset.sum_mul]
      congr 1; apply Finset.sum_congr rfl; intro b _
      simp [Real.one_rpow]
    rw [hterm]
    exact summable_sum (fun m _ => (R.summable_evalDual m h1_mem).mul_left _)
  have hLHS_le : (∑' z : Fin k → ℤ, evalPolyQ P (Real.pi * R.primalNormSq (fun i => (z i : ℝ))) *
      Real.exp (-(Real.pi * R.primalNormSq (fun i => (z i : ℝ))))) ≤ evalPolyQ P 0 := by
    rw [hsumL.tsum_eq_add_tsum_ite (0 : Fin k → ℤ)]
    have h0_eq : evalPolyQ P (Real.pi * R.primalNormSq (fun i => (((0 : Fin k → ℤ) i : ℤ) : ℝ))) *
        Real.exp (-(Real.pi * R.primalNormSq (fun i => (((0 : Fin k → ℤ) i : ℤ) : ℝ)))) = evalPolyQ P 0 := by
      have hz : (fun i : Fin k => (((0 : Fin k → ℤ) i : ℤ) : ℝ)) = 0 := by funext i; simp
      rw [hz, R.primalNormSq_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    rw [h0_eq]
    have hrest_le : (∑' z : Fin k → ℤ, if z = 0 then (0 : ℝ) else
        evalPolyQ P (Real.pi * R.primalNormSq (fun i => (z i : ℝ))) *
          Real.exp (-(Real.pi * R.primalNormSq (fun i => (z i : ℝ))))) ≤ 0 := by
      apply tsum_nonpos
      intro z
      split_ifs with hz
      · exact le_rfl
      · exact mul_nonpos_of_nonpos_of_nonneg (hP _ (hnone z hz)) (le_of_lt (Real.exp_pos _))
    linarith
  have hRHS_ge : evalDualPolyQ k P 0 ≤ ∑' w : Fin k → ℤ,
      evalDualPolyQ k P (Real.pi * R.dualNormSq (fun i => (w i : ℝ))) *
        Real.exp (-(Real.pi * R.dualNormSq (fun i => (w i : ℝ)))) := by
    have h0_eq : evalDualPolyQ k P (Real.pi * R.dualNormSq (fun i => (((0 : Fin k → ℤ) i : ℤ) : ℝ))) *
        Real.exp (-(Real.pi * R.dualNormSq (fun i => (((0 : Fin k → ℤ) i : ℤ) : ℝ)))) = evalDualPolyQ k P 0 := by
      have hz : (fun i : Fin k => (((0 : Fin k → ℤ) i : ℤ) : ℝ)) = 0 := by funext i; simp
      rw [hz, R.dualNormSq_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    rw [← h0_eq]
    exact hsumR.le_tsum (0 : Fin k → ℤ) (fun w _ =>
      mul_nonneg (hQ _ (mul_nonneg (le_of_lt Real.pi_pos) (R.dualNormSq_nonneg _))) (le_of_lt (Real.exp_pos _)))
  have hpois := R.poly_poisson P
  rw [hdet1, div_one, one_mul] at hpois
  linarith

theorem UT.cohn_elkies {k : Nat} (hk : 1 ≤ k) (R : UT k)
    (P : List ℚ) (s0 : ℝ) (hs0 : 0 < s0)
    (h0 : evalPolyQ P 0 < evalDualPolyQ k P 0)
    (hP : ∀ s : ℝ, s0 ≤ s → evalPolyQ P s ≤ 0)
    (hQ : ∀ u : ℝ, 0 ≤ u → 0 ≤ evalDualPolyQ k P u) :
    ∃ z : Fin k → ℤ, z ≠ 0 ∧
      Real.sqrt (R.primalNormSq (fun i => (z i : ℝ))) ≤
        Real.sqrt (s0 / Real.pi) * R.det ^ ((k : ℝ)⁻¹) := by
  let c : ℝ := R.det ^ (-(k : ℝ)⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos R.det_pos _
  let R1 : UT k := R.scale c hc_pos
  have hdet1 : R1.det = 1 := by
    dsimp only [R1]; rw [UT.det_scale]
    have hpow : c ^ k = R.det⁻¹ := by
      dsimp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt R.det_pos)]
      have : -(k : ℝ)⁻¹ * (k : ℝ) = -1 := by field_simp [show (k : ℝ) ≠ 0 by positivity]
      rw [this, Real.rpow_neg_one]
    rw [hpow, inv_mul_cancel₀ (ne_of_gt R.det_pos)]
  obtain ⟨z, hz0, hlt⟩ := R1.cohn_elkies_unit hdet1 P s0 h0 hP hQ
  refine ⟨z, hz0, ?_⟩
  dsimp only [R1] at hlt
  rw [UT.primalNormSq_scale] at hlt
  have hle1 : c ^ 2 * R.primalNormSq (fun i => (z i : ℝ)) ≤ s0 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; linarith
  have hsqrt1 : c * Real.sqrt (R.primalNormSq (fun i => (z i : ℝ))) ≤ Real.sqrt (s0 / Real.pi) := by
    have := Real.sqrt_le_sqrt hle1
    rwa [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc_pos)] at this
  have hc_inv : c⁻¹ = R.det ^ ((k : ℝ)⁻¹) := by
    dsimp only [c]; rw [Real.rpow_neg (le_of_lt R.det_pos), inv_inv]
  calc Real.sqrt (R.primalNormSq (fun i => (z i : ℝ)))
      = c⁻¹ * (c * Real.sqrt (R.primalNormSq (fun i => (z i : ℝ)))) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc_pos), one_mul]
    _ ≤ c⁻¹ * Real.sqrt (s0 / Real.pi) := mul_le_mul_of_nonneg_left hsqrt1 (inv_nonneg.mpr (le_of_lt hc_pos))
    _ = Real.sqrt (s0 / Real.pi) * R.det ^ ((k : ℝ)⁻¹) := by rw [hc_inv, mul_comm]

-- ============================================================================
-- 3. Constructing `UT k` from `GSWitness` (`UT.ofGS`)
-- ============================================================================

private def utOfRows : ∀ {n : Nat} (r : Fin n → ℝ) (_ : ∀ i, 0 < r i) (U : Fin n → Fin n → ℝ), UT n
  | 0, _, _, _ => .nil
  | _ + 1, r, hr, U =>
      .cons (r 0) (hr 0) (fun i => r 0 * U i.succ 0)
        (utOfRows (fun i => r i.succ) (fun i => hr i.succ) (fun i j => U i.succ j.succ))

private theorem utOfRows_det : ∀ {n : Nat} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (U : Fin n → Fin n → ℝ),
    (utOfRows r hr U).det = ∏ i : Fin n, r i
  | 0, _, _, _ => by simp [utOfRows, UT.det]
  | _ + 1, r, hr, U => by
      simp only [utOfRows, UT.det, Fin.prod_univ_succ]
      rw [utOfRows_det]

private theorem utOfRows_primalNormSq :
    ∀ {n : Nat} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (U : Fin n → Fin n → ℝ)
      (_ : ∀ i, U i i = 1) (_ : ∀ i j : Fin n, i < j → U i j = 0) (z : Fin n → ℝ),
      (utOfRows r hr U).primalNormSq z =
        ∑ j : Fin n, (r j) ^ 2 * (∑ i : Fin n, U i j * z i) ^ 2
  | 0, _, _, _, _, _, _ => by simp [utOfRows, UT.primalNormSq]
  | n + 1, r, hr, U, hdiag, hupper, z => by
      simp only [utOfRows, UT.primalNormSq, Fin.sum_univ_succ]
      have h0 : (r 0 * z 0 + ∑ i : Fin n, r 0 * U i.succ 0 * z i.succ) ^ 2 =
          (r 0) ^ 2 * (U 0 0 * z 0 + ∑ i : Fin n, U i.succ 0 * z i.succ) ^ 2 := by
        rw [hdiag 0, one_mul]
        have hfac : ∑ i : Fin n, r 0 * U i.succ 0 * z i.succ = r 0 * ∑ i : Fin n, U i.succ 0 * z i.succ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        rw [hfac]; ring
      rw [h0, utOfRows_primalNormSq _ _ _ (fun i => hdiag i.succ) (fun i j hij => hupper i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))]
      congr 1; apply Finset.sum_congr rfl; intro j _
      rw [hupper 0 j.succ (Fin.succ_pos j), zero_mul, zero_add]

theorem exists_ut_of_basis {k : Nat} (hk1 : 1 ≤ k) (hk12 : k ≤ 12) (basis : Basis k)
    (hdet : basis.det ≠ 0) (hfit : EntriesFit 19 basis) :
    ∃ R : UT k, R.det = |(basis.det : ℝ)| ∧
      ∀ z : Fin k → ℤ, R.primalNormSq (fun i => (z i : ℝ)) =
        (normSqZ (fun t => ∑ i : Fin k, basis t i * z i) : ℝ) := by
  obtain ⟨st0, bstar0, mu0, hB0_eq, gs, _, _, _, _, _, _, _⟩ := init_gs_exists hk1 hk12 basis hdet hfit
  let r : Fin k → ℝ := fun j => Real.sqrt (normSqQ (bstar0 j) : ℝ)
  have hr_pos : ∀ j : Fin k, 0 < r j := fun j =>
    Real.sqrt_pos.mpr (by exact_mod_cast gs.norm_pos j)
  let U : Fin k → Fin k → ℝ := fun i j => (mu0 i j : ℝ)
  refine ⟨utOfRows r hr_pos U, ?_, ?_⟩
  · rw [utOfRows_det]
    have hprod_sq : (∏ j : Fin k, r j) ^ 2 = (basis.det : ℝ) ^ 2 := by
      rw [← Finset.prod_pow]
      have h1 : ∀ j : Fin k, (r j) ^ 2 = (normSqQ (bstar0 j) : ℝ) := fun j =>
        Real.sq_sqrt (le_of_lt (by exact_mod_cast gs.norm_pos j))
      simp_rw [h1]
      have hQ : ∏ j : Fin k, normSqQ (bstar0 j) = (basis.det : ℚ) ^ 2 := by
        have hp := gs.d_prod k le_rfl
        rw [show Finset.univ.filter (fun r : Fin k => r.val < k) = Finset.univ by ext r; simp] at hp
        rw [← hp, gs.dk_eq_det_sq]; push_cast; rfl
      have hR := congrArg (Rat.cast (K := ℝ)) hQ
      simp only [Rat.cast_prod, Rat.cast_pow, Rat.cast_intCast] at hR
      exact hR
    have hprod_pos : 0 ≤ ∏ j : Fin k, r j := Finset.prod_nonneg (fun j _ => le_of_lt (hr_pos j))
    rw [← Real.sqrt_sq hprod_pos, hprod_sq, Real.sqrt_sq_eq_abs]
  · intro z
    rw [utOfRows_primalNormSq r hr_pos U (fun i => by dsimp [U]; rw [gs.diag_one]; simp)
        (fun i j hij => by dsimp [U]; rw [gs.upper_zero i j hij]; simp)]
    have h1 : ∀ j : Fin k, (r j) ^ 2 = (normSqQ (bstar0 j) : ℝ) := fun j =>
      Real.sq_sqrt (le_of_lt (by exact_mod_cast gs.norm_pos j))
    simp_rw [h1]
    -- Show equality in `ℚ`, then cast to `ℝ`!
    suffices hQ : (∑ j : Fin k, normSqQ (bstar0 j) * (∑ i : Fin k, mu0 i j * (z i : ℚ)) ^ 2) =
        (normSqZ (fun t => ∑ i : Fin k, basis t i * z i) : ℚ) by
      have hR := congrArg (Rat.cast (K := ℝ)) hQ
      simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast] at hR
      exact hR
    rw [← normSqQ_cast]
    -- Express `v t = ∑ i, (st0.B i t : ℚ) * (z i : ℚ) = ∑ j, c_j * bstar0 j t`
    let c : Fin k → ℚ := fun j => ∑ i : Fin k, mu0 i j * (z i : ℚ)
    have hv : ∀ t : Fin k, ((∑ i : Fin k, basis t i * z i : ℤ) : ℚ) = ∑ j : Fin k, c j * bstar0 j t := by
      intro t
      push_cast
      have hB : ∀ i : Fin k, (basis t i : ℚ) = ∑ j : Fin k, mu0 i j * bstar0 j t := by
        intro i; rw [← hB0_eq i t, gs.decomp i t]
      simp_rw [hB, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [c]; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    unfold normSqQ dotQ
    simp_rw [hv, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    conv_rhs => rw [Finset.sum_comm]
    symm
    rw [Finset.sum_eq_single j]
    · apply Finset.sum_congr rfl; intro t _; dsimp only [c]; ring
    · intro j' _ hj'
      have horth : ∑ t : Fin k, bstar0 j t * bstar0 j' t = 0 := gs.orth j j' hj'.symm
      have : ∑ t : Fin k, c j * bstar0 j t * (c j' * bstar0 j' t) =
          c j * c j' * ∑ t : Fin k, bstar0 j t * bstar0 j' t := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
      rw [this, horth, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h

end
end HermiteSVP.LLL12
