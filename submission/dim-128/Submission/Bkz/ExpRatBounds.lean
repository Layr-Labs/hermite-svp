import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rational Taylor Bounds on `Real.exp` (`ExpRatBounds`)

Kernel-computable rational lower/upper Taylor bounds on `Real.exp x` (`x ≥ 0`):
- `expLowerRat m x ≤ exp x`
- `exp x ≤ expUpperRat m p x` (for `0 ≤ x ≤ 2^p`)
- `log_le_of_expLower` and `le_log_of_expUpper`.
-/

set_option autoImplicit false

namespace HermiteSVP.Bkz

open scoped BigOperators

/-- Exact rational Taylor lower bound `∑_{i < m} x^i / i! ≤ exp(x)` for `x ≥ 0`. -/
def expLowerRat (m : Nat) (x : Rat) : Rat :=
  ∑ i ∈ Finset.range m, x ^ i / (i.factorial : Rat)

/-- Exact rational upper bound on `exp(x)` for `0 ≤ x ≤ 2^p`, obtained by scaling
`y = x / 2^p ∈ [0, 1]`, applying `Real.exp_bound'` of order `m`, and raising to `2^p`. -/
def expUpperRat (m p : Nat) (x : Rat) : Rat :=
  let y : Rat := x / ((2 ^ p : Nat) : Rat)
  (expLowerRat m y + y ^ m * ((m + 1 : Rat) / ((m.factorial : Rat) * (m : Rat)))) ^ (2 ^ p)

theorem expLowerRat_le_exp {x : Rat} (hx : 0 ≤ x) (m : Nat) :
    (expLowerRat m x : ℝ) ≤ Real.exp (x : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := (x : ℝ)) (by exact_mod_cast hx) m
  have hcast :
      (expLowerRat m x : ℝ) = ∑ i ∈ Finset.range m, (x : ℝ) ^ i / (i.factorial : ℝ) := by
    unfold expLowerRat
    push_cast
    rfl
  rwa [hcast]

theorem exp_le_expUpperRat {x : Rat} (hx : 0 ≤ x) (m p : Nat) (hm : 0 < m)
    (hle : x ≤ ((2 ^ p : Nat) : Rat)) :
    Real.exp (x : ℝ) ≤ (expUpperRat m p x : ℝ) := by
  let y : Rat := x / ((2 ^ p : Nat) : Rat)
  have h2p_pos : (0 : Rat) < ((2 ^ p : Nat) : Rat) := by positivity
  have hy_nn : (0 : ℝ) ≤ (y : ℝ) := by
    have : (0 : Rat) ≤ y := div_nonneg hx h2p_pos.le
    exact_mod_cast this
  have hy_le1 : (y : ℝ) ≤ 1 := by
    have : y ≤ 1 := (div_le_one h2p_pos).mpr hle
    exact_mod_cast this
  have hunit := Real.exp_bound' hy_nn hy_le1 hm
  have hunit_cast :
      ((expLowerRat m y + y ^ m * ((m + 1 : Rat) / ((m.factorial : Rat) * (m : Rat))) : Rat) : ℝ) =
        (∑ i ∈ Finset.range m, (y : ℝ) ^ i / (i.factorial : ℝ)) +
          (y : ℝ) ^ m * ((m : ℝ) + 1) / ((m.factorial : ℝ) * (m : ℝ)) := by
    unfold expLowerRat
    push_cast
    ring
  have hpow_le :
      (Real.exp (y : ℝ)) ^ (2 ^ p) ≤ (expUpperRat m p x : ℝ) := by
    have hbase :
        Real.exp (y : ℝ) ≤
          ((expLowerRat m y + y ^ m * ((m + 1 : Rat) / ((m.factorial : Rat) * (m : Rat))) : Rat) : ℝ) := by
      rw [hunit_cast]
      exact hunit
    have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) hbase (2 ^ p)
    simpa only [expUpperRat, Rat.cast_pow] using hpow
  have hexp_eq : Real.exp (x : ℝ) = (Real.exp (y : ℝ)) ^ (2 ^ p) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [y]
    push_cast
    have h2p_ne : ((2 : ℝ) ^ p) ≠ 0 := by positivity
    field_simp [h2p_ne]
  rw [hexp_eq]
  exact hpow_le

theorem log_le_of_expLower {q r : Rat} (hq : 0 < q) (hr : 0 ≤ r) (m : Nat)
    (h : q ≤ expLowerRat m r) :
    Real.log (q : ℝ) ≤ (r : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hle : (q : ℝ) ≤ Real.exp (r : ℝ) :=
    (show (q : ℝ) ≤ (expLowerRat m r : ℝ) by exact_mod_cast h).trans (expLowerRat_le_exp hr m)
  exact (Real.log_le_iff_le_exp hqR).mpr hle

theorem le_log_of_expUpper {q r : Rat} (hq : 0 < q) (hr : 0 ≤ r) (m p : Nat) (hm : 0 < m)
    (hrle : r ≤ ((2 ^ p : Nat) : Rat)) (h : expUpperRat m p r ≤ q) :
    (r : ℝ) ≤ Real.log (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hle : Real.exp (r : ℝ) ≤ (q : ℝ) :=
    (exp_le_expUpperRat hr m p hm hrle).trans (by exact_mod_cast h)
  exact (Real.le_log_iff_exp_le hqR).mpr hle

end HermiteSVP.Bkz
