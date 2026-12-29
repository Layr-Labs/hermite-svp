import Submission.AS18Sampler1D
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified Q192 Fixed-Point `exp(-x)` (`exp192`)

Defines the exact integer arithmetic function `exp192 (x : Nat) : Nat` matching the
RV64IM `as18_exp192` subroutine (zero lookup tables, zero floating point):
- Clamps `x ≥ 90 * 2^192` to `0` (`exp(-90) < 2^{-129}`).
- Shifts `y = x / 2^12` (`y / 2^192 ∈ [0, 90 / 4096)`).
- Evaluates the degree-20 alternating Taylor polynomial of `exp(-y / 2^192)` in Q192.
- Squares 12 times in Q192 (`acc ← acc * acc / 2^192`), then shifts right by 64 bits.

Proves **`exp192_le_pow2_128`** and **`exp192_approx`**: for ALL `x : Nat`,
`|(exp192 x : ℝ) / 2^128 - Real.exp (-(x : ℝ) / 2^192)| ≤ 2 / 2^128`!
-/

namespace HermiteSVP.AS18

open scoped BigOperators

/-- One Taylor step in Q`M`: `term_j = (term_{j-1} * y / 2^M) / j`. -/
def expTaylorLoop (M y : Nat) : Nat → Nat → Nat → Nat
  | 0, _term, acc => acc
  | n + 1, term, acc =>
    let j := 20 - n
    let term' := (term * y / 2 ^ M) / j
    let acc' := if j % 2 = 1 then acc - term' else acc + term'
    expTaylorLoop M y n term' acc'

/-- `s` repeated squarings in Q`M`: `acc ← (acc * acc) / 2^M`. -/
def expSqLoop (M : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | s + 1, acc => expSqLoop M s ((acc * acc) / 2 ^ M)

/-- Exact integer model of RV64IM `as18_exp192` (full Q192 output in `[0, 2^192]`):
input `x : Nat` in Q192 (`x / 2^192 ≥ 0`), clamps `x ≥ 120 * 2^192` to `0`,
and returns `expSqLoop 192 12 (expTaylorLoop 192 (x / 2^12) 20 (2^192) (2^192))` in Q192. -/
def exp192Raw (x : Nat) : Nat :=
  if 120 * 2 ^ 192 ≤ x then 0
  else
    let y := x / 2 ^ 12
    let e0 := expTaylorLoop 192 y 20 (2 ^ 192) (2 ^ 192)
    expSqLoop 192 12 e0

/-- Exact integer model of Q128-truncated `exp192`:
input `x : Nat` in Q192 (`x / 2^192 ≥ 0`), output in `[0, 2^128]` in Q128. -/
def exp192 (x : Nat) : Nat :=
  if 90 * 2 ^ 192 ≤ x then 0
  else
    let y := x / 2 ^ 12
    let e0 := expTaylorLoop 192 y 20 (2 ^ 192) (2 ^ 192)
    let e12 := expSqLoop 192 12 e0
    e12 / 2 ^ 64

-- =====================================================================
-- 1. Core Real Bounds: `exp(-90) ≤ 2^-129`, `exp(-120) ≤ 2^-170` and Taylor Remainder
-- =====================================================================

/-- `Real.exp (-120) ≤ 1 / 2^170` (from `Real.exp_one_gt_d9`: `2.7182818283 < e`). -/
theorem exp_neg_120_le : Real.exp (-120) ≤ 1 / (2 : ℝ) ^ 170 := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hpow : (2 : ℝ) ^ 170 ≤ (2718 / 1000 : ℝ) ^ 120 := by
    have h1 : (3250000 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 15 := by norm_num
    have h2 : (3250000 : ℝ) ^ 8 ≤ ((2718 / 1000 : ℝ) ^ 15) ^ 8 :=
      pow_le_pow_left₀ (by positivity) h1 8
    have h3 : (2 : ℝ) ^ 170 ≤ (3250000 : ℝ) ^ 8 := by norm_num
    have h5 : ((2718 / 1000 : ℝ) ^ 15) ^ 8 = (2718 / 1000 : ℝ) ^ 120 := by rw [← pow_mul]
    linarith
  have hexp120 : (2 : ℝ) ^ 170 ≤ Real.exp 120 := by
    calc (2 : ℝ) ^ 170 ≤ (2718 / 1000 : ℝ) ^ 120 := hpow
      _ ≤ (Real.exp 1) ^ 120 := pow_le_pow_left₀ (by positivity) he 120
      _ = Real.exp ((120 : Nat) * 1) := (Real.exp_nat_mul 1 120).symm
      _ = Real.exp 120 := by norm_num
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) hexp120

/-- `Real.exp (-90) ≤ 1 / 2^129` (from `Real.exp_one_gt_d9`: `2.7182818283 < e`). -/
theorem exp_neg_90_le : Real.exp (-90) ≤ 1 / (2 : ℝ) ^ 129 := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hpow : (2 : ℝ) ^ 129 ≤ (2718 / 1000 : ℝ) ^ 90 := by
    have h1 : (3250000 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 15 := by norm_num
    have h2 : (3250000 : ℝ) ^ 6 ≤ ((2718 / 1000 : ℝ) ^ 15) ^ 6 :=
      pow_le_pow_left₀ (by positivity) h1 6
    have h3 : (2 : ℝ) ^ 129 ≤ (3250000 : ℝ) ^ 6 := by norm_num
    have h5 : ((2718 / 1000 : ℝ) ^ 15) ^ 6 = (2718 / 1000 : ℝ) ^ 90 := by rw [← pow_mul]
    linarith
  have hexp90 : (2 : ℝ) ^ 129 ≤ Real.exp 90 := by
    calc (2 : ℝ) ^ 129 ≤ (2718 / 1000 : ℝ) ^ 90 := hpow
      _ ≤ (Real.exp 1) ^ 90 := pow_le_pow_left₀ (by positivity) he 90
      _ = Real.exp ((90 : Nat) * 1) := (Real.exp_nat_mul 1 90).symm
      _ = Real.exp 90 := by norm_num
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) hexp90

/-- Taylor remainder for `exp(-t)` on `0 ≤ t ≤ 1` directly from Mathlib's `Real.exp_bound`. -/
theorem abs_exp_neg_sub_taylor_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {n : Nat} (hn : 0 < n) :
    |Real.exp (-t) - ∑ j ∈ Finset.range n, (-t) ^ j / (Nat.factorial j : ℝ)| ≤
      t ^ n * (((n : ℝ) + 1) / ((Nat.factorial n : ℝ) * (n : ℝ))) := by
  have habs : |(-t)| ≤ 1 := by rw [abs_neg, abs_of_nonneg ht0]; exact ht1
  have h := Real.exp_bound (x := -t) (n := n) habs hn
  have htpow : |(-t)| ^ n = t ^ n := by rw [abs_neg, abs_of_nonneg ht0]
  rw [htpow] at h
  simpa only [Nat.cast_succ] using h

/-- Numeric remainder at `n = 21` for `0 ≤ t ≤ 120 / 4096`:
`t^21 * (22 / (21! * 21)) ≤ 1 / 2^172`. -/
theorem taylor21_rem_le_120 {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 120 / 4096) :
    t ^ 21 * (((21 : ℝ) + 1) / ((Nat.factorial 21 : ℝ) * (21 : ℝ))) ≤ 1 / (2 : ℝ) ^ 172 := by
  have h1 : t ^ 21 ≤ (120 / 4096 : ℝ) ^ 21 := pow_le_pow_left₀ ht0 ht 21
  have h2 : (120 / 4096 : ℝ) ^ 21 * (((21 : ℝ) + 1) / ((Nat.factorial 21 : ℝ) * (21 : ℝ))) ≤
      1 / (2 : ℝ) ^ 172 := by
    have hfac : (Nat.factorial 21 : ℝ) = 51090942171709440000 := by norm_num [Nat.factorial]
    rw [hfac]
    norm_num
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2

/-- Numeric remainder at `n = 21` for `0 ≤ t ≤ 90 / 4096`:
`t^21 * (22 / (21! * 21)) ≤ 1 / 2^170`. -/
theorem taylor21_rem_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 90 / 4096) :
    t ^ 21 * (((21 : ℝ) + 1) / ((Nat.factorial 21 : ℝ) * (21 : ℝ))) ≤ 1 / (2 : ℝ) ^ 170 := by
  have h1 : t ^ 21 ≤ (90 / 4096 : ℝ) ^ 21 := pow_le_pow_left₀ ht0 ht 21
  have h2 : (90 / 4096 : ℝ) ^ 21 * (((21 : ℝ) + 1) / ((Nat.factorial 21 : ℝ) * (21 : ℝ))) ≤
      1 / (2 : ℝ) ^ 170 := by
    have hfac : (Nat.factorial 21 : ℝ) = 51090942171709440000 := by norm_num [Nat.factorial]
    rw [hfac]
    norm_num
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2

-- =====================================================================
-- 2. Generic Q`M` Squaring & Taylor Bounds (avoiding concrete `2^192`)
-- =====================================================================

private theorem sq_div_pow2_le {a M : Nat} (ha : a ≤ 2 ^ M) :
    (a * a) / 2 ^ M ≤ 2 ^ M := by
  have hpos : 0 < 2 ^ M := Nat.two_pow_pos M
  rw [Nat.div_le_iff_le_mul_add_pred hpos]
  have h1 : a * a ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul ha ha
  omega

private theorem expSqLoop_le (M s : Nat) {a : Nat} (ha : a ≤ 2 ^ M) :
    expSqLoop M s a ≤ 2 ^ M := by
  induction s generalizing a with
  | zero => exact ha
  | succ s ih => exact ih (sq_div_pow2_le ha)

private theorem sq_div_pow2_err {a M : Nat} :
    |((a * a / 2 ^ M : Nat) : ℝ) / (2 : ℝ) ^ M - ((a : ℝ) / (2 : ℝ) ^ M) ^ 2| ≤
      1 / (2 : ℝ) ^ M := by
  have hM : (0 : ℝ) < (2 : ℝ) ^ M := pow_pos (by norm_num) M
  have hdiv_le : ((a * a / 2 ^ M : Nat) : ℝ) * (2 : ℝ) ^ M ≤ (a : ℝ) * (a : ℝ) := by
    have hnat : a * a / 2 ^ M * 2 ^ M ≤ a * a := Nat.div_mul_le_self (a * a) (2 ^ M)
    have hcast : ((a * a / 2 ^ M * 2 ^ M : Nat) : ℝ) ≤ ((a * a : Nat) : ℝ) := Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hdiv_gt : (a : ℝ) * (a : ℝ) < (((a * a / 2 ^ M : Nat) : ℝ) + 1) * (2 : ℝ) ^ M := by
    have hnat : a * a < (a * a / 2 ^ M + 1) * 2 ^ M := by
      have hdm := Nat.div_add_mod (a * a) (2 ^ M)
      have hlt := Nat.mod_lt (a * a) (Nat.two_pow_pos M)
      rw [Nat.add_mul, one_mul, Nat.mul_comm (a * a / 2 ^ M)] at *
      omega
    have hcast : ((a * a : Nat) : ℝ) < (((a * a / 2 ^ M + 1) * 2 ^ M : Nat) : ℝ) := Nat.cast_lt.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hle1 : ((a * a / 2 ^ M : Nat) : ℝ) / (2 : ℝ) ^ M ≤ ((a : ℝ) / (2 : ℝ) ^ M) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hM (pow_pos hM 2)]
    nlinarith [sq_nonneg ((2 : ℝ) ^ M)]
  have hge1 : ((a : ℝ) / (2 : ℝ) ^ M) ^ 2 - 1 / (2 : ℝ) ^ M <
      ((a * a / 2 ^ M : Nat) : ℝ) / (2 : ℝ) ^ M := by
    have h2 : ((a : ℝ) / (2 : ℝ) ^ M) ^ 2 < (((a * a / 2 ^ M : Nat) : ℝ) + 1) / (2 : ℝ) ^ M := by
      rw [div_pow, div_lt_div_iff₀ (pow_pos hM 2) hM]
      nlinarith [sq_nonneg ((2 : ℝ) ^ M)]
    linarith [show (((a * a / 2 ^ M : Nat) : ℝ) + 1) / (2 : ℝ) ^ M =
      ((a * a / 2 ^ M : Nat) : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ M by ring]
  rw [abs_le]
  constructor <;> linarith

private theorem expSqLoop_err (M s : Nat) {a0 : Nat} {t ε0 : ℝ}
    (ha0 : a0 ≤ 2 ^ M) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hinit : |(a0 : ℝ) / (2 : ℝ) ^ M - t| ≤ ε0) :
    |(expSqLoop M s a0 : ℝ) / (2 : ℝ) ^ M - t ^ (2 ^ s)| ≤
      (2 ^ s : ℝ) * ε0 + ((2 ^ s : ℝ) - 1) * (1 / (2 : ℝ) ^ M) := by
  let seq : Nat → Nat := fun j => expSqLoop M j a0
  have hseq_succ : ∀ j, seq (j + 1) = (seq j * seq j) / 2 ^ M := by
    intro j
    have hcomm : ∀ k a, expSqLoop M (k + 1) a = (expSqLoop M k a * expSqLoop M k a) / 2 ^ M := by
      intro k
      induction k with
      | zero => intro a; rfl
      | succ k ih => intro a; exact ih ((a * a) / 2 ^ M)
    exact hcomm j a0
  let e : Nat → ℝ := fun j => (seq j : ℝ) / (2 : ℝ) ^ M
  have hM : (0 : ℝ) < (2 : ℝ) ^ M := pow_pos (by norm_num) M
  have he0 : ∀ j, 0 ≤ e j := fun j => div_nonneg (Nat.cast_nonneg _) hM.le
  have he1 : ∀ j, e j ≤ 1 := fun j => by
    dsimp only [e]
    have hle : seq j ≤ 2 ^ M := expSqLoop_le M j ha0
    have hcast : (seq j : ℝ) ≤ ((2 ^ M : Nat) : ℝ) := Nat.cast_le.mpr hle
    rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
    exact (div_le_one hM).mpr hcast
  have hstep : ∀ j, |e (j + 1) - (e j) ^ 2| ≤ 1 / (2 : ℝ) ^ M := fun j => by
    dsimp only [e]
    rw [hseq_succ j]
    exact sq_div_pow2_err
  exact iterated_sq_err_le ht0 ht1 he0 he1 hinit hstep s

/-- Exact `j`-th integer Taylor term in Q`M`. -/
def expTerm (M y : Nat) : Nat → Nat
  | 0 => 2 ^ M
  | j + 1 => (expTerm M y j * y / 2 ^ M) / (j + 1)

private theorem expTerm_antitone {M y : Nat} (hy : y ≤ 2 ^ M) (j : Nat) :
    expTerm M y (j + 1) ≤ expTerm M y j := by
  conv_lhs => unfold expTerm
  have h1 : expTerm M y j * y / 2 ^ M ≤ expTerm M y j := by
    have hpos : 0 < 2 ^ M := Nat.two_pow_pos M
    rw [Nat.div_le_iff_le_mul_add_pred hpos]
    have hmul : expTerm M y j * y ≤ 2 ^ M * expTerm M y j := by
      rw [Nat.mul_comm (2 ^ M)]; exact Nat.mul_le_mul_left _ hy
    omega
  exact (Nat.div_le_self _ _).trans h1

private theorem expTaylorLoop_eq_sum {M y : Nat} (hy : y ≤ 2 ^ M) :
    ∀ (k : Nat) (hk : k ≤ 20) (acc : Nat),
      (acc : ℤ) = ∑ j ∈ Finset.range (21 - k), (-1 : ℤ) ^ j * (expTerm M y j : ℤ) →
      ((expTaylorLoop M y k (expTerm M y (20 - k)) acc : Nat) : ℤ) =
        ∑ j ∈ Finset.range 21, (-1 : ℤ) ^ j * (expTerm M y j : ℤ) := by
  intro k
  induction k with
  | zero => intro _ acc hacc; simpa [expTaylorLoop] using hacc
  | succ k ih =>
    intro hk acc hacc
    unfold expTaylorLoop; dsimp only
    have hj_eq : 20 - k = (20 - (k + 1)) + 1 := by omega
    have hterm_eq : (expTerm M y (20 - (k + 1)) * y / 2 ^ M) / (20 - k) =
        expTerm M y (20 - k) := by
      conv_rhs => rw [hj_eq]; unfold expTerm
      rw [← hj_eq]
    rw [hterm_eq]
    have hnext_sum : ((if (20 - k) % 2 = 1 then acc - expTerm M y (20 - k)
        else acc + expTerm M y (20 - k) : Nat) : ℤ) =
        ∑ j ∈ Finset.range (21 - k), (-1 : ℤ) ^ j * (expTerm M y j : ℤ) := by
      have hrange : 21 - k = (21 - (k + 1)) + 1 := by omega
      rw [hrange, Finset.sum_range_succ, ← hacc]
      have hidx : 21 - (k + 1) = 20 - k := by omega
      rw [hidx]
      by_cases hodd : (20 - k) % 2 = 1
      · rw [ite_eq_left hodd]
        have hneg1 : (-1 : ℤ) ^ (20 - k) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
        have hge : expTerm M y (20 - k) ≤ acc := by
          have hpair : ∀ m : Nat, (expTerm M y (2 * m) : ℤ) ≤
              ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ j * (expTerm M y j : ℤ) := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
                  Finset.sum_range_succ, Finset.sum_range_succ]
              have h1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
              have h2 : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
              rw [h1, h2]
              have hant1 : expTerm M y (2 * m + 1) ≤ expTerm M y (2 * m) := expTerm_antitone hy (2 * m)
              have hant2 : expTerm M y (2 * m + 2) ≤ expTerm M y (2 * m + 1) := by
                simpa [show 2 * m + 1 + 1 = 2 * m + 2 by omega] using expTerm_antitone hy (2 * m + 1)
              have h2m2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
              rw [show 2 * (m + 1) = 2 * m + 2 by omega, h2m2]
              omega
          obtain ⟨m, hm⟩ : ∃ m, 20 - k = 2 * m + 1 := ⟨(20 - k) / 2, by omega⟩
          have h2m : 21 - (k + 1) = 2 * m + 1 := by omega
          rw [h2m] at hacc
          have hle1 := hpair m
          have hle2 : expTerm M y (2 * m + 1) ≤ expTerm M y (2 * m) := expTerm_antitone hy (2 * m)
          rw [hm]; omega
        rw [Int.ofNat_sub hge, hneg1]; ring
      · rw [ite_eq_right hodd]
        have hpos1 : (-1 : ℤ) ^ (20 - k) = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
        rw [Nat.cast_add, hpos1]; ring
    exact ih (by omega) _ hnext_sum

theorem expTaylorLoop_le {M y : Nat} (hy : y ≤ 2 ^ M) :
    expTaylorLoop M y 20 (2 ^ M) (2 ^ M) ≤ 2 ^ M := by
  have heq := expTaylorLoop_eq_sum hy 20 (le_refl 20) (2 ^ M) (by simp [expTerm])
  have hle_z : ∑ j ∈ Finset.range 21, (-1 : ℤ) ^ j * (expTerm M y j : ℤ) ≤ (2 ^ M : ℤ) := by
    have hpair : ∀ m : Nat,
        ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℤ) ^ j * (expTerm M y j : ℤ) ≤ (2 ^ M : ℤ) := by
      intro m
      induction m with
      | zero => simp [expTerm]
      | succ m ihm =>
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
        have h2 : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
        rw [h1, h2]
        have hant : expTerm M y (2 * m + 2) ≤ expTerm M y (2 * m + 1) := by
          simpa [show 2 * m + 1 + 1 = 2 * m + 2 by omega] using expTerm_antitone hy (2 * m + 1)
        rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]
        omega
    exact hpair 10
  have hcast : ((expTaylorLoop M y 20 (2 ^ M) (2 ^ M) : Nat) : ℤ) ≤ ((2 ^ M : Nat) : ℤ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using heq ▸ hle_z
  exact Int.ofNat_le.mp hcast

private theorem expTerm_err {M y : Nat} (hy : y ≤ 2 ^ M) (j : Nat) :
    let t : ℝ := (y : ℝ) / (2 : ℝ) ^ M
    0 ≤ t ^ j / (Nat.factorial j : ℝ) - (expTerm M y j : ℝ) / (2 : ℝ) ^ M ∧
    t ^ j / (Nat.factorial j : ℝ) - (expTerm M y j : ℝ) / (2 : ℝ) ^ M ≤
      (2 * (j : ℝ)) / (2 : ℝ) ^ M := by
  intro t
  have hM : (0 : ℝ) < (2 : ℝ) ^ M := pow_pos (by norm_num) M
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hM.le
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    have hcast : (y : ℝ) ≤ ((2 ^ M : Nat) : ℝ) := Nat.cast_le.mpr hy
    rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
    exact (div_le_one hM).mpr hcast
  induction j with
  | zero => unfold expTerm; simp
  | succ j ih =>
    obtain ⟨ih_lo, ih_hi⟩ := ih
    set a := expTerm M y j
    set q1 := a * y / 2 ^ M
    set q2 := q1 / (j + 1)
    have hj1 : (0 : ℝ) < ((j + 1 : Nat) : ℝ) := by positivity
    have hq1_le : (q1 : ℝ) * (2 : ℝ) ^ M ≤ (a : ℝ) * (y : ℝ) := by
      have hn : q1 * 2 ^ M ≤ a * y := Nat.div_mul_le_self (a * y) (2 ^ M)
      have hc : ((q1 * 2 ^ M : Nat) : ℝ) ≤ ((a * y : Nat) : ℝ) := Nat.cast_le.mpr hn
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have hq2_le : (q2 : ℝ) * ((j + 1 : Nat) : ℝ) ≤ (q1 : ℝ) := by
      have hn : q2 * (j + 1) ≤ q1 := Nat.div_mul_le_self q1 (j + 1)
      have hc : ((q2 * (j + 1) : Nat) : ℝ) ≤ (q1 : ℝ) := Nat.cast_le.mpr hn
      simpa only [Nat.cast_mul] using hc
    have hq1_gt : (a : ℝ) * (y : ℝ) < ((q1 : ℝ) + 1) * (2 : ℝ) ^ M := by
      have hn : a * y < (q1 + 1) * 2 ^ M := by
        have hdm : 2 ^ M * q1 + (a * y) % 2 ^ M = a * y := Nat.div_add_mod (a * y) (2 ^ M)
        have hlt := Nat.mod_lt (a * y) (Nat.two_pow_pos M)
        rw [Nat.add_mul, one_mul, Nat.mul_comm q1]; omega
      have hc : ((a * y : Nat) : ℝ) < (((q1 + 1) * 2 ^ M : Nat) : ℝ) := Nat.cast_lt.mpr hn
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hc
    have hq2_gt : (q1 : ℝ) < ((q2 : ℝ) + 1) * ((j + 1 : Nat) : ℝ) := by
      have hn : q1 < (q2 + 1) * (j + 1) := by
        have hdm : (j + 1) * q2 + q1 % (j + 1) = q1 := Nat.div_add_mod q1 (j + 1)
        have hlt : q1 % (j + 1) < j + 1 := Nat.mod_lt q1 (Nat.succ_pos j)
        rw [Nat.add_mul, one_mul, Nat.mul_comm q2]; omega
      have hc : (q1 : ℝ) < (((q2 + 1) * (j + 1) : Nat) : ℝ) := Nat.cast_lt.mpr hn
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hc
    have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : Nat) : ℝ) * (Nat.factorial j : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hstep_exact : t ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) =
        (t ^ j / (Nat.factorial j : ℝ)) * (t / ((j + 1 : Nat) : ℝ)) := by
      rw [pow_succ, hfac]; ring
    have hq1_div : (q1 : ℝ) / (2 : ℝ) ^ M ≤ (a : ℝ) / (2 : ℝ) ^ M * t := by
      dsimp only [t]
      rw [div_mul_div_comm, div_le_div_iff₀ hM (mul_pos hM hM)]
      nlinarith
    have hq2_div : (q2 : ℝ) / (2 : ℝ) ^ M ≤ ((q1 : ℝ) / (2 : ℝ) ^ M) / ((j + 1 : Nat) : ℝ) := by
      rw [div_div, div_le_div_iff₀ hM (mul_pos hM hj1)]
      nlinarith
    have hq1_lo : (a : ℝ) / (2 : ℝ) ^ M * t - 1 / (2 : ℝ) ^ M < (q1 : ℝ) / (2 : ℝ) ^ M := by
      dsimp only [t]
      have h1 : (a : ℝ) * (y : ℝ) / ((2 : ℝ) ^ M * (2 : ℝ) ^ M) < ((q1 : ℝ) + 1) / (2 : ℝ) ^ M := by
        rw [div_lt_div_iff₀ (mul_pos hM hM) hM]; nlinarith
      have h2 : (a : ℝ) / (2 : ℝ) ^ M * ((y : ℝ) / (2 : ℝ) ^ M) =
          (a : ℝ) * (y : ℝ) / ((2 : ℝ) ^ M * (2 : ℝ) ^ M) := by ring
      have h3 : ((q1 : ℝ) + 1) / (2 : ℝ) ^ M = (q1 : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ M := by ring
      linarith
    have hq2_lo : ((q1 : ℝ) / (2 : ℝ) ^ M) / ((j + 1 : Nat) : ℝ) - 1 / (2 : ℝ) ^ M <
        (q2 : ℝ) / (2 : ℝ) ^ M := by
      have h1 : (q1 : ℝ) / ((2 : ℝ) ^ M * ((j + 1 : Nat) : ℝ)) < ((q2 : ℝ) + 1) / (2 : ℝ) ^ M := by
        rw [div_lt_div_iff₀ (mul_pos hM hj1) hM]; nlinarith
      have h2 : ((q1 : ℝ) / (2 : ℝ) ^ M) / ((j + 1 : Nat) : ℝ) =
          (q1 : ℝ) / ((2 : ℝ) ^ M * ((j + 1 : Nat) : ℝ)) := by rw [div_div]
      have h3 : ((q2 : ℝ) + 1) / (2 : ℝ) ^ M = (q2 : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ M := by ring
      linarith
    change 0 ≤ t ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) - (q2 : ℝ) / (2 : ℝ) ^ M ∧
      t ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) - (q2 : ℝ) / (2 : ℝ) ^ M ≤
      (2 * ((j + 1 : Nat) : ℝ)) / (2 : ℝ) ^ M
    constructor
    · rw [hstep_exact]
      have h3 : (a : ℝ) / (2 : ℝ) ^ M * t / ((j + 1 : Nat) : ℝ) ≤
          (t ^ j / (Nat.factorial j : ℝ)) * (t / ((j + 1 : Nat) : ℝ)) := by
        have : (a : ℝ) / (2 : ℝ) ^ M * t / ((j + 1 : Nat) : ℝ) =
            ((a : ℝ) / (2 : ℝ) ^ M) * (t / ((j + 1 : Nat) : ℝ)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg ht0 hj1.le)
      have h4 : ((q1 : ℝ) / (2 : ℝ) ^ M) / ((j + 1 : Nat) : ℝ) ≤
          (a : ℝ) / (2 : ℝ) ^ M * t / ((j + 1 : Nat) : ℝ) :=
        div_le_div_of_nonneg_right hq1_div hj1.le
      linarith
    · rw [hstep_exact]
      have htj_le : t / ((j + 1 : Nat) : ℝ) ≤ 1 := by
        rw [div_le_one hj1]
        have : (1 : ℝ) ≤ ((j + 1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_pos j
        have h2d : 2 / (2 : ℝ) ^ M = 1 / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ M := by ring
        linarith
      have hmul_err : (t ^ j / (Nat.factorial j : ℝ) - (a : ℝ) / (2 : ℝ) ^ M) *
          (t / ((j + 1 : Nat) : ℝ)) ≤ (2 * (j : ℝ)) / (2 : ℝ) ^ M := by
        calc (t ^ j / (Nat.factorial j : ℝ) - (a : ℝ) / (2 : ℝ) ^ M) * (t / ((j + 1 : Nat) : ℝ))
            ≤ (2 * (j : ℝ)) / (2 : ℝ) ^ M * 1 :=
              mul_le_mul ih_hi htj_le (div_nonneg ht0 hj1.le) (div_nonneg (by positivity) hM.le)
          _ = (2 * (j : ℝ)) / (2 : ℝ) ^ M := mul_one _
      have h1j : 1 / (2 : ℝ) ^ M / ((j + 1 : Nat) : ℝ) ≤ 1 / (2 : ℝ) ^ M := by
        have : (1 : ℝ) ≤ ((j + 1 : Nat) : ℝ) := by exact_mod_cast Nat.succ_pos j
        exact div_le_self (div_nonneg zero_le_one hM.le) this
      have hstep_lo : (a : ℝ) / (2 : ℝ) ^ M * (t / ((j + 1 : Nat) : ℝ)) -
          2 / (2 : ℝ) ^ M < (q2 : ℝ) / (2 : ℝ) ^ M := by
        have hq1_j : ((a : ℝ) / (2 : ℝ) ^ M * t - 1 / (2 : ℝ) ^ M) / ((j + 1 : Nat) : ℝ) <
            ((q1 : ℝ) / (2 : ℝ) ^ M) / ((j + 1 : Nat) : ℝ) :=
          div_lt_div_of_pos_right hq1_lo hj1
        have hsub : ((a : ℝ) / (2 : ℝ) ^ M * t - 1 / (2 : ℝ) ^ M) / ((j + 1 : Nat) : ℝ) =
            (a : ℝ) / (2 : ℝ) ^ M * (t / ((j + 1 : Nat) : ℝ)) -
            1 / (2 : ℝ) ^ M / ((j + 1 : Nat) : ℝ) := by ring
        have h2d : 2 / (2 : ℝ) ^ M = 1 / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ M := by ring
        linarith
      have hcast_j : (2 * ((j + 1 : Nat) : ℝ)) / (2 : ℝ) ^ M =
          (2 * (j : ℝ)) / (2 : ℝ) ^ M + 2 / (2 : ℝ) ^ M := by push_cast; ring
      linarith

private theorem expTaylor_approx_gen {M y : Nat} (hy : y ≤ 2 ^ M)
    (ht_le : (y : ℝ) / (2 : ℝ) ^ M ≤ 90 / 4096) :
    |(expTaylorLoop M y 20 (2 ^ M) (2 ^ M) : ℝ) / (2 : ℝ) ^ M -
      Real.exp (-((y : ℝ) / (2 : ℝ) ^ M))| ≤
      420 / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ 170 := by
  set t : ℝ := (y : ℝ) / (2 : ℝ) ^ M
  have hM : (0 : ℝ) < (2 : ℝ) ^ M := pow_pos (by norm_num) M
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hM.le
  have ht1 : t ≤ 1 := ht_le.trans (by norm_num)
  have he0_eq := expTaylorLoop_eq_sum hy 20 (le_refl 20) (2 ^ M) (by simp [expTerm])
  have he0_real : (expTaylorLoop M y 20 (2 ^ M) (2 ^ M) : ℝ) / (2 : ℝ) ^ M =
      ∑ j ∈ Finset.range 21, (-1 : ℝ) ^ j * ((expTerm M y j : ℝ) / (2 : ℝ) ^ M) := by
    have hc : ((expTaylorLoop M y 20 (2 ^ M) (2 ^ M) : ℤ) : ℝ) =
        ∑ j ∈ Finset.range 21, (-1 : ℝ) ^ j * (expTerm M y j : ℝ) := by
      have h' : (expTaylorLoop M y 20 (2 ^ M) (2 ^ M) : ℤ) =
          ∑ j ∈ Finset.range 21, (-1 : ℤ) ^ j * (expTerm M y j : ℤ) := he0_eq
      rw [h']; push_cast; rfl
    rw [Int.cast_natCast] at hc
    rw [hc, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have he0_tay_err : |(expTaylorLoop M y 20 (2 ^ M) (2 ^ M) : ℝ) / (2 : ℝ) ^ M -
      ∑ j ∈ Finset.range 21, (-t) ^ j / (Nat.factorial j : ℝ)| ≤ 420 / (2 : ℝ) ^ M := by
    rw [he0_real, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range 21, ((-1 : ℝ) ^ j * ((expTerm M y j : ℝ) / (2 : ℝ) ^ M) -
            (-t) ^ j / (Nat.factorial j : ℝ))|
        ≤ ∑ j ∈ Finset.range 21, |(-1 : ℝ) ^ j * ((expTerm M y j : ℝ) / (2 : ℝ) ^ M) -
            (-t) ^ j / (Nat.factorial j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range 21, (2 * (j : ℝ)) / (2 : ℝ) ^ M := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hneg : (-t) ^ j = (-1 : ℝ) ^ j * t ^ j := by rw [← mul_pow, neg_one_mul]
          rw [hneg, mul_div_assoc, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm]
          obtain ⟨hlo, hhi⟩ := expTerm_err hy j
          rw [abs_of_nonneg hlo]; exact hhi
      _ = 420 / (2 : ℝ) ^ M := by
          rw [← Finset.sum_div]
          congr 1
          norm_num [Finset.sum_range_succ]
  have htay_rem := (abs_exp_neg_sub_taylor_le ht0 ht1 (n := 21) (by decide)).trans
    (taylor21_rem_le ht0 ht_le)
  have htri := abs_sub_le ((expTaylorLoop M y 20 (2 ^ M) (2 ^ M) : ℝ) / (2 : ℝ) ^ M)
    (∑ j ∈ Finset.range 21, (-t) ^ j / (Nat.factorial j : ℝ)) (Real.exp (-t))
  rw [abs_sub_comm (∑ j ∈ Finset.range 21, (-t) ^ j / (Nat.factorial j : ℝ)) (Real.exp (-t))] at htri
  linarith

private theorem shift_trunc_err_gen (M K x : Nat) (hM : (0 : ℝ) < (2 : ℝ) ^ M) :
    let y := x / 2 ^ K
    let t : ℝ := (y : ℝ) / (2 : ℝ) ^ M
    |Real.exp (-((2 ^ K : ℝ) * t)) - Real.exp (-(x : ℝ) / (2 : ℝ) ^ M)| ≤
      (2 ^ K : ℝ) / (2 : ℝ) ^ M := by
  intro y t
  have h2K_pos : 0 < 2 ^ K := Nat.two_pow_pos K
  have hdm : y * 2 ^ K ≤ x ∧ x < y * 2 ^ K + 2 ^ K := by
    have h1 : y * 2 ^ K + x % 2 ^ K = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x (2 ^ K)
    have h2 := Nat.mod_lt x h2K_pos
    omega
  have hle_t : (2 ^ K : ℝ) * t ≤ (x : ℝ) / (2 : ℝ) ^ M := by
    dsimp only [t]; rw [mul_div_assoc', div_le_div_iff_of_pos_right hM]
    have hc : ((y * 2 ^ K : Nat) : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hdm.1
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using hc
  have hdiff_t : (x : ℝ) / (2 : ℝ) ^ M - (2 ^ K : ℝ) * t ≤ (2 ^ K : ℝ) / (2 : ℝ) ^ M := by
    dsimp only [t]
    have hc : (x : ℝ) < ((y * 2 ^ K + 2 ^ K : Nat) : ℝ) := Nat.cast_lt.mpr hdm.2
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
    rw [sub_le_iff_le_add]
    have : (2 ^ K : ℝ) / (2 : ℝ) ^ M + (2 ^ K : ℝ) * ((y : ℝ) / (2 : ℝ) ^ M) =
        ((y : ℝ) * (2 ^ K : ℝ) + (2 ^ K : ℝ)) / (2 : ℝ) ^ M := by ring
    rw [this]
    exact (div_le_div_iff_of_pos_right hM).mpr hc.le
  have hexp_ge : Real.exp (-(x : ℝ) / (2 : ℝ) ^ M) ≤ Real.exp (-((2 ^ K : ℝ) * t)) :=
    Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  rw [abs_of_nonneg (by linarith)]
  have h1 : Real.exp (-((2 ^ K : ℝ) * t)) - Real.exp (-(x : ℝ) / (2 : ℝ) ^ M) =
      Real.exp (-((2 ^ K : ℝ) * t)) * (1 - Real.exp (-((x : ℝ) / (2 : ℝ) ^ M - (2 ^ K : ℝ) * t))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [h1]
  have h1m : 1 - Real.exp (-((x : ℝ) / (2 : ℝ) ^ M - (2 ^ K : ℝ) * t)) ≤
      (x : ℝ) / (2 : ℝ) ^ M - (2 ^ K : ℝ) * t := by
    have := Real.add_one_le_exp (-((x : ℝ) / (2 : ℝ) ^ M - (2 ^ K : ℝ) * t)); linarith
  have hexp1 : Real.exp (-((2 ^ K : ℝ) * t)) ≤ 1 := by
    have : 0 ≤ (2 ^ K : ℝ) * t := mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hM.le)
    exact Real.exp_le_one_iff.mpr (by linarith)
  have h1m_nn : 0 ≤ 1 - Real.exp (-((x : ℝ) / (2 : ℝ) ^ M - (2 ^ K : ℝ) * t)) := by
    have : Real.exp (-((x : ℝ) / (2 : ℝ) ^ M - (2 ^ K : ℝ) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    linarith
  calc Real.exp (-((2 ^ K : ℝ) * t)) * (1 - Real.exp (-((x : ℝ) / (2 : ℝ) ^ M - (2 ^ K : ℝ) * t)))
      ≤ 1 * ((x : ℝ) / (2 : ℝ) ^ M - (2 ^ K : ℝ) * t) := mul_le_mul hexp1 h1m h1m_nn zero_le_one
    _ ≤ (2 ^ K : ℝ) / (2 : ℝ) ^ M := by linarith

private theorem rshift_err_gen (A B e : Nat) :
    |((e / 2 ^ B : Nat) : ℝ) / (2 : ℝ) ^ A - (e : ℝ) / (2 : ℝ) ^ (A + B)| ≤ 1 / (2 : ℝ) ^ A := by
  have hA : (0 : ℝ) < (2 : ℝ) ^ A := pow_pos (by norm_num) A
  have hB : (0 : ℝ) < (2 : ℝ) ^ B := pow_pos (by norm_num) B
  have hAB : (2 : ℝ) ^ (A + B) = (2 : ℝ) ^ A * (2 : ℝ) ^ B := pow_add 2 A B
  have hle1 : ((e / 2 ^ B : Nat) : ℝ) * (2 : ℝ) ^ B ≤ (e : ℝ) := by
    have hn : e / 2 ^ B * 2 ^ B ≤ e := Nat.div_mul_le_self e (2 ^ B)
    have hc : ((e / 2 ^ B * 2 ^ B : Nat) : ℝ) ≤ (e : ℝ) := Nat.cast_le.mpr hn
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
  have hgt1 : (e : ℝ) < (((e / 2 ^ B : Nat) : ℝ) + 1) * (2 : ℝ) ^ B := by
    have hn : e < (e / 2 ^ B + 1) * 2 ^ B := by
      have hdm := Nat.div_add_mod e (2 ^ B)
      have hlt := Nat.mod_lt e (Nat.two_pow_pos B)
      rw [Nat.add_mul, one_mul, Nat.mul_comm (e / 2 ^ B)] at *; omega
    have hc : (e : ℝ) < (((e / 2 ^ B + 1) * 2 ^ B : Nat) : ℝ) := Nat.cast_lt.mpr hn
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hc
  rw [hAB, abs_le]
  constructor
  · have h2 : (e : ℝ) / ((2 : ℝ) ^ A * (2 : ℝ) ^ B) < (((e / 2 ^ B : Nat) : ℝ) + 1) / (2 : ℝ) ^ A := by
      rw [div_lt_div_iff₀ (mul_pos hA hB) hA]; nlinarith
    have h3 : (((e / 2 ^ B : Nat) : ℝ) + 1) / (2 : ℝ) ^ A =
        ((e / 2 ^ B : Nat) : ℝ) / (2 : ℝ) ^ A + 1 / (2 : ℝ) ^ A := by ring
    linarith
  · have h2 : ((e / 2 ^ B : Nat) : ℝ) / (2 : ℝ) ^ A ≤ (e : ℝ) / ((2 : ℝ) ^ A * (2 : ℝ) ^ B) := by
      rw [div_le_div_iff₀ hA (mul_pos hA hB)]; nlinarith
    have h1A : 0 ≤ 1 / (2 : ℝ) ^ A := div_nonneg zero_le_one hA.le
    linarith

-- =====================================================================
-- 3. Final Concrete `exp192` Theorems
-- =====================================================================

/-- `exp192 x ≤ 2^128` for EVERY `x : Nat`! -/
theorem exp192_le_pow2_128 (x : Nat) : exp192 x ≤ 2 ^ 128 := by
  unfold exp192
  split_ifs with h
  · exact Nat.zero_le _
  · have hy : x / 2 ^ 12 ≤ 2 ^ 192 := by
      have hpos : 0 < 2 ^ 12 := Nat.two_pow_pos 12
      rw [Nat.div_le_iff_le_mul_add_pred hpos]
      have : 90 * 2 ^ 192 ≤ 2 ^ 192 * 2 ^ 12 := by
        rw [Nat.mul_comm 90]; exact Nat.mul_le_mul_left _ (by decide)
      omega
    have he0 := expTaylorLoop_le hy
    have he12 := expSqLoop_le 192 12 he0
    have hpos : 0 < 2 ^ 64 := Nat.two_pow_pos 64
    rw [Nat.div_le_iff_le_mul_add_pred hpos]
    have hmul : 2 ^ 192 = 2 ^ 128 * 2 ^ 64 := by rw [← pow_add]
    omega

private theorem exp192_approx_gen (A B K : Nat) (hA : A = 128) (hB : B = 64) (hK : K = 12) (x : Nat) :
    |(exp192 x : ℝ) / (2 : ℝ) ^ A - Real.exp (-(x : ℝ) / (2 : ℝ) ^ (A + B))| ≤ 2 / (2 : ℝ) ^ A := by
  have hM : (0 : ℝ) < (2 : ℝ) ^ (A + B) := pow_pos (by norm_num) (A + B)
  have hApos : (0 : ℝ) < (2 : ℝ) ^ A := pow_pos (by norm_num) A
  have hBpos : (0 : ℝ) < (2 : ℝ) ^ B := pow_pos (by norm_num) B
  have hAB_eq : A + B = 192 := by omega
  unfold exp192
  split_ifs with hx
  · simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hge90 : (90 : ℝ) ≤ (x : ℝ) / (2 : ℝ) ^ (A + B) := by
      rw [le_div_iff₀ hM]
      have hx' : 90 * 2 ^ (A + B) ≤ x := by rwa [hAB_eq]
      have hc : ((90 * 2 ^ (A + B) : Nat) : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hx'
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have h1 : Real.exp (-(x : ℝ) / (2 : ℝ) ^ (A + B)) ≤ Real.exp (-90) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    have h2 : 1 / (2 : ℝ) ^ 129 ≤ 2 / (2 : ℝ) ^ A := by
      have h129 : (2 : ℝ) ^ 129 = (2 : ℝ) ^ A * 2 := by rw [hA, pow_succ]
      rw [h129, div_le_div_iff₀ (mul_pos hApos (by norm_num)) hApos]; linarith
    exact h1.trans (exp_neg_90_le.trans h2)
  · dsimp only
    have hy_le : x / 2 ^ K ≤ 2 ^ (A + B) := by
      have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
      rw [Nat.div_le_iff_le_mul_add_pred hpos]
      have h90 : 90 ≤ 2 ^ K := by rw [hK]; decide
      have : 90 * 2 ^ (A + B) ≤ 2 ^ (A + B) * 2 ^ K := by
        rw [Nat.mul_comm 90]; exact Nat.mul_le_mul_left _ h90
      rw [hAB_eq] at this ⊢; omega
    have ht_le : ((x / 2 ^ K : Nat) : ℝ) / (2 : ℝ) ^ (A + B) ≤ 90 / 4096 := by
      have hynat : x / 2 ^ K * 2 ^ K ≤ 90 * 2 ^ (A + B) := by
        have h1 := Nat.div_mul_le_self x (2 ^ K)
        rw [hAB_eq]; omega
      have hc : ((x / 2 ^ K * 2 ^ K : Nat) : ℝ) ≤ ((90 * 2 ^ (A + B) : Nat) : ℝ) := Nat.cast_le.mpr hynat
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
      rw [div_le_div_iff₀ hM (by norm_num)]
      have h2K : (2 : ℝ) ^ K = 4096 := by rw [hK]; norm_num
      rw [h2K] at hc; linarith
    have he0_err := expTaylor_approx_gen hy_le ht_le
    have ht0 : 0 ≤ ((x / 2 ^ K : Nat) : ℝ) / (2 : ℝ) ^ (A + B) := div_nonneg (Nat.cast_nonneg _) hM.le
    have hsq_err := expSqLoop_err (A + B) K (expTaylorLoop_le hy_le)
      (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) he0_err
    have hexp_pow : (Real.exp (-(((x / 2 ^ K : Nat) : ℝ) / (2 : ℝ) ^ (A + B)))) ^ (2 ^ K) =
        Real.exp (-((2 ^ K : ℝ) * (((x / 2 ^ K : Nat) : ℝ) / (2 : ℝ) ^ (A + B)))) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp_pow] at hsq_err
    have htrunc_err := shift_trunc_err_gen (A + B) K x hM
    set e12 := expSqLoop (A + B) K (expTaylorLoop (A + B) (x / 2 ^ K) 20 (2 ^ (A + B)) (2 ^ (A + B)))
    have hshift_err := rshift_err_gen A B e12
    have hsum_tiny : (2 ^ K : ℝ) * (420 / (2 : ℝ) ^ (A + B) + 1 / (2 : ℝ) ^ 170) +
        ((2 ^ K : ℝ) - 1) * (1 / (2 : ℝ) ^ (A + B)) + (2 ^ K : ℝ) / (2 : ℝ) ^ (A + B) ≤ 1 / (2 : ℝ) ^ A := by
      have hP1 : (2 : ℝ) ^ (A + B) = (2 : ℝ) ^ A * (2 : ℝ) ^ B := pow_add 2 A B
      have hP2 : (2 : ℝ) ^ 170 = (2 : ℝ) ^ A * (2 : ℝ) ^ 42 := by rw [hA, ← pow_add]
      have hnum : (2 ^ K : ℝ) * (420 / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ 42) +
          ((2 ^ K : ℝ) - 1) * (1 / (2 : ℝ) ^ B) + (2 ^ K : ℝ) / (2 : ℝ) ^ B ≤ 1 := by
        rw [hK, hB]; norm_num
      have hfac : (2 ^ K : ℝ) * (420 / ((2 : ℝ) ^ A * (2 : ℝ) ^ B) + 1 / ((2 : ℝ) ^ A * (2 : ℝ) ^ 42)) +
          ((2 ^ K : ℝ) - 1) * (1 / ((2 : ℝ) ^ A * (2 : ℝ) ^ B)) + (2 ^ K : ℝ) / ((2 : ℝ) ^ A * (2 : ℝ) ^ B) =
          ((2 ^ K : ℝ) * (420 / (2 : ℝ) ^ B + 1 / (2 : ℝ) ^ 42) +
          ((2 ^ K : ℝ) - 1) * (1 / (2 : ℝ) ^ B) + (2 ^ K : ℝ) / (2 : ℝ) ^ B) / (2 : ℝ) ^ A := by ring
      rw [hP1, hP2, hfac]
      exact div_le_div_of_nonneg_right hnum hApos.le
    have htri1 := abs_sub_le (((e12 / 2 ^ B : Nat) : ℝ) / (2 : ℝ) ^ A)
      ((e12 : ℝ) / (2 : ℝ) ^ (A + B)) (Real.exp (-(x : ℝ) / (2 : ℝ) ^ (A + B)))
    have htri2 := abs_sub_le ((e12 : ℝ) / (2 : ℝ) ^ (A + B))
      (Real.exp (-((2 ^ K : ℝ) * (((x / 2 ^ K : Nat) : ℝ) / (2 : ℝ) ^ (A + B)))))
      (Real.exp (-(x : ℝ) / (2 : ℝ) ^ (A + B)))
    have h2div : 2 / (2 : ℝ) ^ A = 1 / (2 : ℝ) ^ A + 1 / (2 : ℝ) ^ A := by ring
    have he12_eq : expSqLoop 192 12 (expTaylorLoop 192 (x / 2 ^ 12) 20 (2 ^ 192) (2 ^ 192)) / 2 ^ 64 =
        e12 / 2 ^ B := by
      dsimp only [e12]; rw [hAB_eq, hK, hB]
    rw [he12_eq]
    linarith

/-- **Complete Q192 Fixed-Point `exp(-x)` Approximation Theorem**:
For EVERY `x : Nat`,
`|(exp192 x : ℝ) / 2^128 - Real.exp (-(x : ℝ) / 2^192)| ≤ 2 / 2^128`! -/
theorem exp192_approx (x : Nat) :
    |(exp192 x : ℝ) / (2 : ℝ) ^ 128 - Real.exp (-(x : ℝ) / (2 : ℝ) ^ 192)| ≤ 2 / (2 : ℝ) ^ 128 :=
  exp192_approx_gen 128 64 12 rfl rfl rfl x

/-- `exp192Raw x ≤ 2^192` for EVERY `x : Nat`! -/
theorem exp192Raw_le_pow2_192 (x : Nat) : exp192Raw x ≤ 2 ^ 192 := by
  unfold exp192Raw
  split_ifs with h
  · exact Nat.zero_le _
  · have hy : x / 2 ^ 12 ≤ 2 ^ 192 := by
      have hpos : 0 < 2 ^ 12 := Nat.two_pow_pos 12
      rw [Nat.div_le_iff_le_mul_add_pred hpos]
      have : 120 * 2 ^ 192 ≤ 2 ^ 192 * 2 ^ 12 := by
        rw [Nat.mul_comm 120]; exact Nat.mul_le_mul_left _ (by decide)
      omega
    exact expSqLoop_le 192 12 (expTaylorLoop_le hy)

private theorem expTaylor_approx_120 {M y : Nat} (hy : y ≤ 2 ^ M)
    (ht_le : (y : ℝ) / (2 : ℝ) ^ M ≤ 120 / 4096) :
    |(expTaylorLoop M y 20 (2 ^ M) (2 ^ M) : ℝ) / (2 : ℝ) ^ M -
      Real.exp (-((y : ℝ) / (2 : ℝ) ^ M))| ≤
      420 / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ 172 := by
  set t : ℝ := (y : ℝ) / (2 : ℝ) ^ M
  have hM : (0 : ℝ) < (2 : ℝ) ^ M := pow_pos (by norm_num) M
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hM.le
  have ht1 : t ≤ 1 := ht_le.trans (by norm_num)
  have he0_eq := expTaylorLoop_eq_sum hy 20 (le_refl 20) (2 ^ M) (by simp [expTerm])
  have he0_real : (expTaylorLoop M y 20 (2 ^ M) (2 ^ M) : ℝ) / (2 : ℝ) ^ M =
      ∑ j ∈ Finset.range 21, (-1 : ℝ) ^ j * ((expTerm M y j : ℝ) / (2 : ℝ) ^ M) := by
    have hc : ((expTaylorLoop M y 20 (2 ^ M) (2 ^ M) : ℤ) : ℝ) =
        ∑ j ∈ Finset.range 21, (-1 : ℝ) ^ j * (expTerm M y j : ℝ) := by
      have h' : (expTaylorLoop M y 20 (2 ^ M) (2 ^ M) : ℤ) =
          ∑ j ∈ Finset.range 21, (-1 : ℤ) ^ j * (expTerm M y j : ℤ) := he0_eq
      rw [h']; push_cast; rfl
    rw [Int.cast_natCast] at hc
    rw [hc, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have he0_tay_err : |(expTaylorLoop M y 20 (2 ^ M) (2 ^ M) : ℝ) / (2 : ℝ) ^ M -
      ∑ j ∈ Finset.range 21, (-t) ^ j / (Nat.factorial j : ℝ)| ≤ 420 / (2 : ℝ) ^ M := by
    rw [he0_real, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range 21, ((-1 : ℝ) ^ j * ((expTerm M y j : ℝ) / (2 : ℝ) ^ M) -
            (-t) ^ j / (Nat.factorial j : ℝ))|
        ≤ ∑ j ∈ Finset.range 21, |(-1 : ℝ) ^ j * ((expTerm M y j : ℝ) / (2 : ℝ) ^ M) -
            (-t) ^ j / (Nat.factorial j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range 21, (2 * (j : ℝ)) / (2 : ℝ) ^ M := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hpow : (-t) ^ j = (-1 : ℝ) ^ j * t ^ j := by rw [neg_eq_neg_one_mul, mul_pow]
          rw [hpow, mul_div_assoc, ← mul_sub, abs_mul]
          have habs1 : |(-1 : ℝ) ^ j| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
          rw [habs1, one_mul, abs_sub_comm]
          have ⟨hlo, hhi⟩ := expTerm_err hy j
          rw [abs_of_nonneg hlo]; exact hhi
      _ = (∑ j ∈ Finset.range 21, (2 * (j : ℝ))) / (2 : ℝ) ^ M := (Finset.sum_div _ _ _).symm
      _ = 420 / (2 : ℝ) ^ M := by
          congr 1; simp [Finset.sum_range_succ]; norm_num
  have hrem := (abs_exp_neg_sub_taylor_le ht0 ht1 (n := 21) (by omega)).trans (taylor21_rem_le_120 ht0 ht_le)
  have htri := abs_sub_le
    ((expTaylorLoop M y 20 (2 ^ M) (2 ^ M) : ℝ) / (2 : ℝ) ^ M)
    (∑ j ∈ Finset.range 21, (-t) ^ j / (Nat.factorial j : ℝ))
    (Real.exp (-t))
  rw [abs_sub_comm (∑ j ∈ Finset.range 21, (-t) ^ j / (Nat.factorial j : ℝ)) (Real.exp (-t))] at htri
  linarith

private theorem inv_two_pow_le {a b : Nat} (h : a ≤ b) :
    1 / (2 : ℝ) ^ b ≤ 1 / (2 : ℝ) ^ a :=
  one_div_le_one_div_of_le (pow_pos two_pos a) (pow_le_pow_right₀ (by norm_num) h)

private theorem exp192Raw_approx_gen (M K E : Nat) (hM : M = 192) (hK : K = 12) (hE : E = 159) (x : Nat) :
    |(exp192Raw x : ℝ) / (2 : ℝ) ^ M - Real.exp (-(x : ℝ) / (2 : ℝ) ^ M)| ≤ 1 / (2 : ℝ) ^ E := by
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ M := pow_pos (by norm_num) M
  have hEpos : (0 : ℝ) < (2 : ℝ) ^ E := pow_pos (by norm_num) E
  unfold exp192Raw
  split_ifs with hx
  · simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hge120 : (120 : ℝ) ≤ (x : ℝ) / (2 : ℝ) ^ M := by
      rw [le_div_iff₀ hMpos]
      have hx' : 120 * 2 ^ M ≤ x := by rwa [hM]
      have hc : ((120 * 2 ^ M : Nat) : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hx'
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
    have h1 : Real.exp (-(x : ℝ) / (2 : ℝ) ^ M) ≤ Real.exp (-120) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    have h2 : 1 / (2 : ℝ) ^ 170 ≤ 1 / (2 : ℝ) ^ E := inv_two_pow_le (by omega)
    exact h1.trans (exp_neg_120_le.trans h2)
  · dsimp only
    have hy_le : x / 2 ^ K ≤ 2 ^ M := by
      have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
      rw [Nat.div_le_iff_le_mul_add_pred hpos]
      have h120 : 120 ≤ 2 ^ K := by rw [hK]; decide
      have : 120 * 2 ^ M ≤ 2 ^ M * 2 ^ K := by
        rw [Nat.mul_comm 120]; exact Nat.mul_le_mul_left _ h120
      rw [hM] at this ⊢; omega
    have ht_le : ((x / 2 ^ K : Nat) : ℝ) / (2 : ℝ) ^ M ≤ 120 / 4096 := by
      have hynat : x / 2 ^ K * 2 ^ K ≤ 120 * 2 ^ M := by
        have h1 := Nat.div_mul_le_self x (2 ^ K)
        rw [hM]; omega
      have hc : ((x / 2 ^ K * 2 ^ K : Nat) : ℝ) ≤ ((120 * 2 ^ M : Nat) : ℝ) := Nat.cast_le.mpr hynat
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
      rw [div_le_div_iff₀ hMpos (by norm_num)]
      have h2K : (2 : ℝ) ^ K = 4096 := by rw [hK]; norm_num
      rw [h2K] at hc; linarith
    have he0_err := expTaylor_approx_120 hy_le ht_le
    have ht0 : 0 ≤ ((x / 2 ^ K : Nat) : ℝ) / (2 : ℝ) ^ M := div_nonneg (Nat.cast_nonneg _) hMpos.le
    have hsq_err := expSqLoop_err M K (expTaylorLoop_le hy_le)
      (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) he0_err
    have hexp_pow : (Real.exp (-(((x / 2 ^ K : Nat) : ℝ) / (2 : ℝ) ^ M))) ^ (2 ^ K) =
        Real.exp (-((2 ^ K : ℝ) * (((x / 2 ^ K : Nat) : ℝ) / (2 : ℝ) ^ M))) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp_pow] at hsq_err
    have htrunc_err := shift_trunc_err_gen M K x hMpos
    set e12 := expSqLoop M K (expTaylorLoop M (x / 2 ^ K) 20 (2 ^ M) (2 ^ M))
    have hsum_tiny : (2 ^ K : ℝ) * (420 / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ 172) +
        ((2 ^ K : ℝ) - 1) * (1 / (2 : ℝ) ^ M) + (2 ^ K : ℝ) / (2 : ℝ) ^ M ≤ 1 / (2 : ℝ) ^ E := by
      have hP1 : (2 : ℝ) ^ M = (2 : ℝ) ^ E * (2 : ℝ) ^ 33 := by
        rw [show M = E + 33 by omega, pow_add]
      have hP2 : (2 : ℝ) ^ 172 = (2 : ℝ) ^ E * (2 : ℝ) ^ 13 := by
        rw [show (172 : Nat) = E + 13 by omega, pow_add]
      have hnum : (2 ^ K : ℝ) * (420 / (2 : ℝ) ^ 33 + 1 / (2 : ℝ) ^ 13) +
          ((2 ^ K : ℝ) - 1) * (1 / (2 : ℝ) ^ 33) + (2 ^ K : ℝ) / (2 : ℝ) ^ 33 ≤ 1 := by
        rw [hK]; norm_num
      have hfac : (2 ^ K : ℝ) * (420 / ((2 : ℝ) ^ E * (2 : ℝ) ^ 33) + 1 / ((2 : ℝ) ^ E * (2 : ℝ) ^ 13)) +
          ((2 ^ K : ℝ) - 1) * (1 / ((2 : ℝ) ^ E * (2 : ℝ) ^ 33)) + (2 ^ K : ℝ) / ((2 : ℝ) ^ E * (2 : ℝ) ^ 33) =
          ((2 ^ K : ℝ) * (420 / (2 : ℝ) ^ 33 + 1 / (2 : ℝ) ^ 13) +
          ((2 ^ K : ℝ) - 1) * (1 / (2 : ℝ) ^ 33) + (2 ^ K : ℝ) / (2 : ℝ) ^ 33) / (2 : ℝ) ^ E := by ring
      rw [hP1, hP2, hfac]
      exact div_le_div_of_nonneg_right hnum hEpos.le
    have htri := abs_sub_le ((e12 : ℝ) / (2 : ℝ) ^ M)
      (Real.exp (-((2 ^ K : ℝ) * (((x / 2 ^ K : Nat) : ℝ) / (2 : ℝ) ^ M))))
      (Real.exp (-(x : ℝ) / (2 : ℝ) ^ M))
    have he12_eq : expSqLoop 192 12 (expTaylorLoop 192 (x / 2 ^ 12) 20 (2 ^ 192) (2 ^ 192)) = e12 := by
      dsimp only [e12]; rw [hM, hK]
    rw [he12_eq]
    linarith

/-- **Full Q192 Fixed-Point `exp(-x)` Approximation Theorem (192-bit output)**:
For EVERY `x : Nat`,
`|(exp192Raw x : ℝ) / 2^192 - Real.exp (-(x : ℝ) / 2^192)| ≤ 1 / 2^159`! -/
theorem exp192Raw_approx (x : Nat) :
    |(exp192Raw x : ℝ) / (2 : ℝ) ^ 192 - Real.exp (-(x : ℝ) / (2 : ℝ) ^ 192)| ≤ 1 / (2 : ℝ) ^ 159 :=
  exp192Raw_approx_gen 192 12 159 rfl rfl rfl x

end HermiteSVP.AS18
