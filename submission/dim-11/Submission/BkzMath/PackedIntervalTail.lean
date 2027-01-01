import Submission.BkzMath.PackedInterval

/-! A half-line sign check using the same radix-packed interval checker on
    the reversed coefficient list: x ≥ n > 0 corresponds to 0 < 1/x ≤ 1/n. -/
set_option autoImplicit false
namespace HermiteSVP.Bkz.PackedInterval
open HermiteSVP.Bkz.CohnElkiesCert

private theorem eval_append_one (p : List Int) (a : Int) (x : ℝ) :
    polyEvalR (p ++ [a]) x = polyEvalR p x + (a : ℝ) * x ^ p.length := by
  induction p with
  | nil => simp [polyEvalR]
  | cons b p ih =>
    simp only [List.cons_append, polyEvalR, ih, List.length_cons, pow_succ]
    ring

private theorem eval_reverse_mul (p : List Int) (x : ℝ) (hx : x ≠ 0) :
    polyEvalR p.reverse x⁻¹ * x ^ (p.length - 1) = polyEvalR p x := by
  induction p with
  | nil => simp [polyEvalR]
  | cons a p ih =>
    cases p with
    | nil => simp [polyEvalR]
    | cons b q =>
      let t := b :: q
      change polyEvalR (a :: t).reverse x⁻¹ * x ^ ((a :: t).length - 1) = polyEvalR (a :: t) x
      change polyEvalR t.reverse x⁻¹ * x ^ (t.length - 1) = polyEvalR t x at ih
      have hlen : t.length - 1 + 1 = t.length := by simp [t]
      have hp : x ^ t.length = x ^ (t.length - 1) * x := by rw [← pow_succ, hlen]
      simp only [List.reverse_cons, eval_append_one, List.length_reverse, List.length_cons, Nat.add_sub_cancel]
      calc
        (polyEvalR t.reverse x⁻¹ + (a : ℝ) * (x⁻¹) ^ t.length) * x ^ t.length =
            (polyEvalR t.reverse x⁻¹ * x ^ (t.length - 1)) * x + (a : ℝ) * (x⁻¹ * x) ^ t.length := by
              rw [mul_pow, add_mul]
              congr 1
              · rw [hp]; ring
              · ring
        _ = polyEvalR (a :: t) x := by
          rw [ih, inv_mul_cancel₀ hx, one_pow, mul_one]
          simp only [polyEvalR]
          ring

theorem packedTail_nonneg (p : List Int) (n : Nat) (hn : 0 < n)
    (h : packedSignCheck p.reverse 0 1 n = true)
    (x : ℝ) (hx : (n : ℝ) ≤ x) : 0 ≤ polyEvalR p x := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hxR : 0 < x := hnR.trans_le hx
  have hupper : x⁻¹ ≤ (1 : ℝ) / n := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hnR hx
  have hlo : (0 : ℝ) / (n : ℝ) ≤ x⁻¹ := by simpa only [zero_div] using (inv_nonneg.mpr hxR.le)
  have hhi : x⁻¹ ≤ ((1 : Nat) : ℝ) / n := by simpa using hupper
  have hv := packedInterval_nonneg p.reverse 0 1 n hn (by decide) h x⁻¹ (by simpa using hlo) hhi
  rw [← eval_reverse_mul p x hxR.ne']
  exact mul_nonneg hv (pow_nonneg hxR.le _)

#print axioms packedTail_nonneg
end HermiteSVP.Bkz.PackedInterval
