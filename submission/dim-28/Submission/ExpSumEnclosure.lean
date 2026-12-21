import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Certified Fixed-Point Rational Taylor Enclosure for Exponential Sums

Provides a kernel-decidable (`by decide`, zero `native_decide` / `Lean.ofReduceBool`)
positivity verifier for real exponential sums of the form
```
  Ψ(t) = ∑ (β_j, A_j), A_j * exp(-π * β_j * t) ≥ 0   for all t ≥ t0,
```
after factoring out the slowest-decaying positive exponential `exp(-π * β_0 * t) > 0`
so `diff_j = β_j - β_0 ≥ 0`:
1. **Compact intervals `[tc - δ, tc + δ]`**: Uses fixed-point `Int` interval arithmetic at scale
   `2^P` (e.g., `P = 64` or `96`), Mathlib's 20-digit `Real.pi_gt_d20` / `Real.pi_lt_d20`, range-reduced
   `exp(-x) = (exp(-x / 2^K))^(2^K)` enclosed via `Real.exp_bound`, and combined Taylor
   polynomial coefficients `P_m(tc)` around `tc` so large alternating `|A_j|` cancel *before*
   interval width `δ^m` is applied.
2. **Asymptotic tail `t ≥ tTail`**: Uses monotonicity of `exp(-π * diff_j * t)` for `diff_j ≥ 0`
   together with the same upper bound `(iExpNeg ...).hi` at `tTail`.

### Attribution
Built on Mathlib's `Real.exp_bound` (`Mathlib.Analysis.Complex.Exponential`) and 20-digit `π`
bounds (`Mathlib.Analysis.Real.Pi.Bounds`) to certify Pure-Gaussian Cohn–Elkies (2003) LP bounds.
-/

set_option autoImplicit false

namespace HermiteSVP.CohnElkies.Enclosure

open scoped BigOperators
open Real

/-! ## Integer Floor/Ceil Division & Fixed-Point Intervals `IVal` -/

/-- Force an `Int`'s inner `Nat` payload to a reduced GMP `nat_lit` inside Lean's kernel
by routing through `Int.neg` (`Int.negOfNat` pattern-matches `Nat`, preventing lazy expression-tree
buildup inside `Int.ofNat` across iterated interval squarings). -/
def intStrict (x : Int) : Int := -(-x)

@[simp] theorem intStrict_eq (x : Int) : intStrict x = x := neg_neg x

/-- Floor integer division `⌊a / b⌋` for `b > 0` (Lean's `Int.ediv`, strictly reduced). -/
def divFloor (a b : Int) : Int := intStrict (a / b)

/-- Ceiling integer division `⌈a / b⌉` for `b > 0`. -/
def divCeil (a b : Int) : Int := -((-a) / b)

theorem divFloor_mul_le (a : Int) {b : Int} (hb : 0 < b) :
    divFloor a b * b ≤ a := by
  unfold divFloor; rw [intStrict_eq]
  exact Int.ediv_mul_le a (ne_of_gt hb)

theorem le_divCeil_mul (a : Int) {b : Int} (hb : 0 < b) :
    a ≤ divCeil a b * b := by
  unfold divCeil
  have h := Int.ediv_mul_le (-a) (ne_of_gt hb)
  linarith

theorem divFloor_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ divFloor a b := by
  unfold divFloor; rw [intStrict_eq]
  exact Int.ediv_nonneg ha hb.le

theorem divCeil_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ divCeil a b := by
  by_contra hlt
  push Not at hlt
  have h1 : divCeil a b ≤ -1 := by omega
  have h2 : divCeil a b * b ≤ (-1) * b := mul_le_mul_of_nonneg_right h1 hb.le
  have h3 := le_divCeil_mul a hb
  omega

/-- Fixed-point interval `[lo / 2^P, hi / 2^P]`. -/
structure IVal where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- `I.Contains P x` means `I.lo ≤ 2^P * x ≤ I.hi`. -/
def IVal.Contains (P : ℕ) (I : IVal) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ (2 : ℝ) ^ P * x ∧ (2 : ℝ) ^ P * x ≤ (I.hi : ℝ)

def scaleInt (P : ℕ) : Int := Int.ofNat (Nat.pow 2 P)

theorem scaleInt_pos (P : ℕ) : 0 < scaleInt P := by
  unfold scaleInt
  have h : 0 < Nat.pow 2 P := Nat.pow_pos (by decide)
  exact Int.natCast_pos.mpr h

theorem scaleInt_cast (P : ℕ) : ((scaleInt P : Int) : ℝ) = (2 : ℝ) ^ P := by
  unfold scaleInt
  have h : Nat.pow 2 P = 2 ^ P := rfl
  rw [Int.ofNat_eq_coe, h]
  push_cast
  rfl

def iZero : IVal := ⟨0, 0⟩

theorem contains_iZero (P : ℕ) : iZero.Contains P 0 := by
  simp [IVal.Contains, iZero]

def iOne (P : ℕ) : IVal := ⟨scaleInt P, scaleInt P⟩

theorem contains_iOne (P : ℕ) : (iOne P).Contains P 1 := by
  simp [IVal.Contains, iOne, scaleInt_cast]

def iFromInt (P : ℕ) (c : Int) : IVal := ⟨c * scaleInt P, c * scaleInt P⟩

theorem contains_iFromInt (P : ℕ) (c : Int) : (iFromInt P c).Contains P (c : ℝ) := by
  simp only [IVal.Contains, iFromInt, Int.cast_mul, scaleInt_cast]
  constructor <;> linarith

def iOfRat (P : ℕ) (q : ℚ) : IVal :=
  ⟨divFloor (q.num * scaleInt P) (q.den : Int),
   divCeil  (q.num * scaleInt P) (q.den : Int)⟩

theorem contains_iOfRat (P : ℕ) (q : ℚ) : (iOfRat P q).Contains P (q : ℝ) := by
  have hden_pos : (0 : Int) < (q.den : Int) := by exact_mod_cast q.pos
  have hdenR_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hlo := divFloor_mul_le (q.num * scaleInt P) hden_pos
  have hhi := le_divCeil_mul (q.num * scaleInt P) hden_pos
  have hloR : ((divFloor (q.num * scaleInt P) (q.den : Int) : Int) : ℝ) * (q.den : ℝ) ≤
      (q.num : ℝ) * (2 : ℝ) ^ P := by
    have : (((divFloor (q.num * scaleInt P) (q.den : Int) * (q.den : Int)) : Int) : ℝ) ≤
        (((q.num * scaleInt P) : Int) : ℝ) := by exact_mod_cast hlo
    simpa [Int.cast_mul, scaleInt_cast] using this
  have hhiR : (q.num : ℝ) * (2 : ℝ) ^ P ≤
      ((divCeil (q.num * scaleInt P) (q.den : Int) : Int) : ℝ) * (q.den : ℝ) := by
    have : (((q.num * scaleInt P) : Int) : ℝ) ≤
        (((divCeil (q.num * scaleInt P) (q.den : Int) * (q.den : Int)) : Int) : ℝ) := by
      exact_mod_cast hhi
    simpa [Int.cast_mul, scaleInt_cast] using this
  have hq : (2 : ℝ) ^ P * (q : ℝ) = ((q.num : ℝ) * (2 : ℝ) ^ P) / (q.den : ℝ) := by
    rw [Rat.cast_def]; ring
  refine ⟨?_, ?_⟩ <;> rw [hq]
  · exact (le_div_iff₀ hdenR_pos).mpr hloR
  · exact (div_le_iff₀ hdenR_pos).mpr hhiR

theorem iOfRat_lo_nonneg (P : ℕ) {q : ℚ} (hq : 0 ≤ q) : 0 ≤ (iOfRat P q).lo := by
  apply divFloor_nonneg
  · exact mul_nonneg (Rat.num_nonneg.mpr hq) (scaleInt_pos P).le
  · exact_mod_cast q.pos

/-- 20-digit enclosure of `π` from `Real.pi_gt_d20` and `Real.pi_lt_d20`. -/
def iPi (P : ℕ) : IVal :=
  ⟨divFloor (314159265358979323846 * scaleInt P) (10 ^ 20 : Int),
   divCeil  (314159265358979323847 * scaleInt P) (10 ^ 20 : Int)⟩

theorem contains_iPi (P : ℕ) : (iPi P).Contains P Real.pi := by
  have hgt : (314159265358979323846 : ℝ) / (10 ^ 20 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20; norm_num at h ⊢; exact h
  have hlt : Real.pi < (314159265358979323847 : ℝ) / (10 ^ 20 : ℝ) := by
    have h := Real.pi_lt_d20; norm_num at h ⊢; exact h
  have hd_pos : (0 : Int) < (10 ^ 20 : Int) := by decide
  have hdR_pos : (0 : ℝ) < (10 ^ 20 : ℝ) := by positivity
  have hSP_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have h10 : (100000000000000000000 : ℝ) = (10 : ℝ) ^ 20 := by norm_num
  have hlo : (((iPi P).lo : Int) : ℝ) * (10 ^ 20 : ℝ) ≤
      (314159265358979323846 : ℝ) * (2 : ℝ) ^ P := by
    have := divFloor_mul_le (314159265358979323846 * scaleInt P) hd_pos
    have hR : (((divFloor (314159265358979323846 * scaleInt P) (10 ^ 20 : Int) * (10 ^ 20 : Int)) : Int) : ℝ) ≤
        (((314159265358979323846 * scaleInt P) : Int) : ℝ) := by exact_mod_cast this
    rw [← h10]
    simpa [iPi, Int.cast_mul, scaleInt_cast] using hR
  have hhi : (314159265358979323847 : ℝ) * (2 : ℝ) ^ P ≤
      (((iPi P).hi : Int) : ℝ) * (10 ^ 20 : ℝ) := by
    have := le_divCeil_mul (314159265358979323847 * scaleInt P) hd_pos
    have hR : (((314159265358979323847 * scaleInt P) : Int) : ℝ) ≤
        (((divCeil (314159265358979323847 * scaleInt P) (10 ^ 20 : Int) * (10 ^ 20 : Int)) : Int) : ℝ) := by
      exact_mod_cast this
    rw [← h10]
    simpa [iPi, Int.cast_mul, scaleInt_cast] using hR
  constructor
  · have h1 : ((iPi P).lo : ℝ) ≤ (2 : ℝ) ^ P * ((314159265358979323846 : ℝ) / (10 ^ 20 : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hdR_pos]; linarith
    nlinarith
  · have h2 : (2 : ℝ) ^ P * ((314159265358979323847 : ℝ) / (10 ^ 20 : ℝ)) ≤ ((iPi P).hi : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hdR_pos]; linarith
    nlinarith

theorem iPi_lo_nonneg (P : ℕ) : 0 ≤ (iPi P).lo :=
  divFloor_nonneg (mul_nonneg (by decide) (scaleInt_pos P).le) (by decide)

def iAdd (a b : IVal) : IVal := ⟨intStrict (a.lo + b.lo), intStrict (a.hi + b.hi)⟩

theorem contains_iAdd {P : ℕ} {a b : IVal} {x y : ℝ}
    (ha : a.Contains P x) (hb : b.Contains P y) :
    (iAdd a b).Contains P (x + y) := by
  simp only [IVal.Contains, iAdd, intStrict_eq, Int.cast_add] at ha hb ⊢
  constructor <;> linarith

def iSub (a b : IVal) : IVal := ⟨intStrict (a.lo - b.hi), intStrict (a.hi - b.lo)⟩

theorem contains_iSub {P : ℕ} {a b : IVal} {x y : ℝ}
    (ha : a.Contains P x) (hb : b.Contains P y) :
    (iSub a b).Contains P (x - y) := by
  simp only [IVal.Contains, iSub, intStrict_eq, Int.cast_sub] at ha hb ⊢
  constructor <;> linarith

def iScaleInt (c : Int) (a : IVal) : IVal :=
  if 0 ≤ c then ⟨intStrict (c * a.lo), intStrict (c * a.hi)⟩
  else ⟨intStrict (c * a.hi), intStrict (c * a.lo)⟩

theorem contains_iScaleInt {P : ℕ} (c : Int) {a : IVal} {x : ℝ}
    (ha : a.Contains P x) :
    (iScaleInt c a).Contains P ((c : ℝ) * x) := by
  unfold iScaleInt
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    simp only [IVal.Contains, intStrict_eq, Int.cast_mul] at ha ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  · push Not at hc
    have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast hc.le
    simp only [IVal.Contains, intStrict_eq, Int.cast_mul] at ha ⊢
    exact ⟨by nlinarith, by nlinarith⟩

def iDivNat (a : IVal) (d : ℕ) : IVal :=
  ⟨divFloor a.lo (d : Int), divCeil a.hi (d : Int)⟩

theorem contains_iDivNat {P : ℕ} {a : IVal} {x : ℝ} (d : ℕ) (hd : 0 < d)
    (ha : a.Contains P x) :
    (iDivNat a d).Contains P (x / (d : ℝ)) := by
  have hdI : (0 : Int) < (d : Int) := by exact_mod_cast hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlo : (((iDivNat a d).lo : Int) : ℝ) * (d : ℝ) ≤ (a.lo : ℝ) := by
    have := divFloor_mul_le a.lo hdI
    have hR : (((divFloor a.lo (d : Int) * (d : Int)) : Int) : ℝ) ≤ (a.lo : ℝ) := by
      exact_mod_cast this
    simpa [iDivNat, Int.cast_mul] using hR
  have hhi : (a.hi : ℝ) ≤ (((iDivNat a d).hi : Int) : ℝ) * (d : ℝ) := by
    have := le_divCeil_mul a.hi hdI
    have hR : (a.hi : ℝ) ≤ (((divCeil a.hi (d : Int) * (d : Int)) : Int) : ℝ) := by
      exact_mod_cast this
    simpa [iDivNat, Int.cast_mul] using hR
  refine ⟨?_, ?_⟩
  · rw [mul_div_assoc', le_div_iff₀ hdR]; linarith [ha.1]
  · rw [mul_div_assoc', div_le_iff₀ hdR]; linarith [ha.2]

theorem iDivNat_lo_nonneg {a : IVal} {d : ℕ} (ha : 0 ≤ a.lo) (hd : 0 < d) :
    0 ≤ (iDivNat a d).lo :=
  divFloor_nonneg ha (by exact_mod_cast hd)

/-- Non-negative interval multiplication `[a.lo, a.hi] * [b.lo, b.hi]` scaled by `2^P`. -/
def iMulNonneg (P : ℕ) (a b : IVal) : IVal :=
  ⟨divFloor (a.lo * b.lo) (scaleInt P),
   divCeil  (a.hi * b.hi) (scaleInt P)⟩

theorem iMulNonneg_lo_nonneg (P : ℕ) {a b : IVal} (ha : 0 ≤ a.lo) (hb : 0 ≤ b.lo) :
    0 ≤ (iMulNonneg P a b).lo :=
  divFloor_nonneg (mul_nonneg ha hb) (scaleInt_pos P)

theorem contains_iMulNonneg {P : ℕ} {a b : IVal} {x y : ℝ}
    (ha0 : 0 ≤ a.lo) (hb0 : 0 ≤ b.lo) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a.Contains P x) (hb : b.Contains P y) :
    (iMulNonneg P a b).Contains P (x * y) := by
  have hSP_I := scaleInt_pos P
  have hSP : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have ha0R : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha0
  have hb0R : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb0
  have hprod_lo : (a.lo : ℝ) * (b.lo : ℝ) ≤ ((2 : ℝ) ^ P * x) * ((2 : ℝ) ^ P * y) :=
    mul_le_mul ha.1 hb.1 hb0R (by positivity)
  have hprod_hi : ((2 : ℝ) ^ P * x) * ((2 : ℝ) ^ P * y) ≤ (a.hi : ℝ) * (b.hi : ℝ) :=
    mul_le_mul ha.2 hb.2 (by positivity) (le_trans ha0R (le_trans ha.1 ha.2))
  have hfl : (((iMulNonneg P a b).lo : Int) : ℝ) * (2 : ℝ) ^ P ≤ (a.lo : ℝ) * (b.lo : ℝ) := by
    have := divFloor_mul_le (a.lo * b.lo) hSP_I
    have hR : (((divFloor (a.lo * b.lo) (scaleInt P) * scaleInt P) : Int) : ℝ) ≤
        (((a.lo * b.lo) : Int) : ℝ) := by exact_mod_cast this
    simpa [iMulNonneg, Int.cast_mul, scaleInt_cast] using hR
  have hcl : (a.hi : ℝ) * (b.hi : ℝ) ≤ (((iMulNonneg P a b).hi : Int) : ℝ) * (2 : ℝ) ^ P := by
    have := le_divCeil_mul (a.hi * b.hi) hSP_I
    have hR : (((a.hi * b.hi) : Int) : ℝ) ≤
        (((divCeil (a.hi * b.hi) (scaleInt P) * scaleInt P) : Int) : ℝ) := by
      exact_mod_cast this
    simpa [iMulNonneg, Int.cast_mul, scaleInt_cast] using hR
  have hrew : ((2 : ℝ) ^ P * x) * ((2 : ℝ) ^ P * y) = ((2 : ℝ) ^ P * (x * y)) * (2 : ℝ) ^ P := by
    ring
  rw [hrew] at hprod_lo hprod_hi
  exact ⟨le_of_mul_le_mul_right (le_trans hfl hprod_lo) hSP,
         le_of_mul_le_mul_right (le_trans hprod_hi hcl) hSP⟩

/-! ## Range-Reduced Exponential Enclosure `iExpNeg` via `Real.exp_bound` -/

/-- Taylor partial sum `∑_{m = 0}^{N - 1} (-y)^m / m!` enclosed in `IVal`, starting from `m = 1`. -/
def expNegTaylorLoop (P : ℕ) (iy : IVal) : ℕ → ℕ → IVal → IVal → IVal
  | 0, _, _, acc => acc
  | k + 1, m, yPow, acc =>
      let yPow' := iMulNonneg P yPow iy
      let term := iDivNat yPow' m.factorial
      let acc' := if m % 2 = 1 then iSub acc term else iAdd acc term
      expNegTaylorLoop P iy k (m + 1) yPow' acc'

/-- Non-negative interval power `iy ^ m` for `m : ℕ`. -/
def iPowNonneg (P : ℕ) (iy : IVal) : ℕ → IVal
  | 0 => iOne P
  | m + 1 => iMulNonneg P (iPowNonneg P iy m) iy

theorem iPowNonneg_lo_nonneg (P : ℕ) {iy : IVal} (hiy : 0 ≤ iy.lo) :
    ∀ m : ℕ, 0 ≤ (iPowNonneg P iy m).lo
  | 0 => (scaleInt_pos P).le
  | m + 1 => iMulNonneg_lo_nonneg P (iPowNonneg_lo_nonneg P hiy m) hiy

theorem contains_iPowNonneg (P : ℕ) {iy : IVal} {y : ℝ}
    (hiy0 : 0 ≤ iy.lo) (hy : 0 ≤ y) (hiy : iy.Contains P y) :
    ∀ m : ℕ, (iPowNonneg P iy m).Contains P (y ^ m)
  | 0 => by simpa [iPowNonneg] using contains_iOne P
  | m + 1 => by
      rw [pow_succ]
      exact contains_iMulNonneg (iPowNonneg_lo_nonneg P hiy0 m) hiy0
        (pow_nonneg hy m) hy (contains_iPowNonneg P hiy0 hy hiy m) hiy

/-- Explicit non-recursive sum of Taylor terms `m = 0 .. N - 1` of `exp(-y)` for easy induction. -/
def iExpNegTaylorSum (P : ℕ) (iy : IVal) : ℕ → IVal
  | 0 => iZero
  | m + 1 =>
      let prev := iExpNegTaylorSum P iy m
      let term := iDivNat (iPowNonneg P iy m) m.factorial
      if m % 2 = 1 then iSub prev term else iAdd prev term

theorem contains_iExpNegTaylorSum (P : ℕ) {iy : IVal} {y : ℝ}
    (hiy0 : 0 ≤ iy.lo) (hy : 0 ≤ y) (hiy : iy.Contains P y) :
    ∀ n : ℕ, (iExpNegTaylorSum P iy n).Contains P
      (∑ m ∈ Finset.range n, (-y) ^ m / (m.factorial : ℝ))
  | 0 => by simpa [iExpNegTaylorSum] using contains_iZero P
  | m + 1 => by
      rw [Finset.sum_range_succ]
      dsimp only [iExpNegTaylorSum]
      have hprev := contains_iExpNegTaylorSum P hiy0 hy hiy m
      have hpow := contains_iPowNonneg P hiy0 hy hiy m
      have hterm : (iDivNat (iPowNonneg P iy m) m.factorial).Contains P
          (y ^ m / (m.factorial : ℝ)) :=
        contains_iDivNat m.factorial (Nat.factorial_pos m) hpow
      split_ifs with hodd
      · have hneg_pow : (-y) ^ m = -(y ^ m) := by
          rcases Nat.odd_iff.mpr hodd with ⟨k, rfl⟩
          rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul]
        rw [hneg_pow, neg_div, ← sub_eq_add_neg]
        exact contains_iSub hprev hterm
      · have heven : m % 2 = 0 := by omega
        have hpos_pow : (-y) ^ m = y ^ m := by
          rcases Nat.even_iff.mpr heven with ⟨k, hk⟩
          rw [hk, neg_pow, Even.neg_one_pow ⟨k, rfl⟩, one_mul]
        rw [hpos_pow]
        exact contains_iAdd hprev hterm

/-- Repeated squaring `K` times on a non-negative `IVal`. -/
def iSquareIter (P : ℕ) : ℕ → IVal → IVal
  | 0, iv => iv
  | k + 1, iv => iSquareIter P k (iMulNonneg P iv iv)

theorem iSquareIter_lo_nonneg (P : ℕ) :
    ∀ (k : ℕ) {iv : IVal}, 0 ≤ iv.lo → 0 ≤ (iSquareIter P k iv).lo
  | 0, _, h => h
  | k + 1, _, h => iSquareIter_lo_nonneg P k (iMulNonneg_lo_nonneg P h h)

theorem contains_iSquareIter (P : ℕ) :
    ∀ (k : ℕ) {iv : IVal} {z : ℝ}, 0 ≤ iv.lo → 0 ≤ z → iv.Contains P z →
      (iSquareIter P k iv).Contains P (z ^ (2 ^ k))
  | 0, iv, z, _, _, hiv => by simpa [iSquareIter] using hiv
  | k + 1, iv, z, hiv0, hz, hiv => by
      have hsq : (iMulNonneg P iv iv).Contains P (z ^ 2) := by
        rw [sq]; exact contains_iMulNonneg hiv0 hiv0 hz hz hiv hiv
      have hih := contains_iSquareIter P k (iMulNonneg_lo_nonneg P hiv0 hiv0) (sq_nonneg z) hsq
      have hpow : (z ^ 2) ^ (2 ^ k) = z ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ']
      rwa [hpow] at hih

/-- Fast linear-pass computation of `(N!, iy ^ N, iExpNegTaylorSum P iy N)` in `N` interval
multiplications instead of `O(N²)` calls to `iPowNonneg` and `Nat.factorial`. -/
def iExpNegTaylorFastAux (P : ℕ) (iy : IVal) :
    ℕ → ℕ → ℕ → IVal → IVal → ℕ × IVal × IVal
  | 0, _, fact, yPow, acc => (fact, yPow, acc)
  | k + 1, m, fact, yPow, acc =>
      let term := iDivNat yPow fact
      let acc' := if m % 2 = 1 then iSub acc term else iAdd acc term
      iExpNegTaylorFastAux P iy k (m + 1) ((m + 1) * fact) (iMulNonneg P yPow iy) acc'

theorem iExpNegTaylorFastAux_eq (P : ℕ) (iy : IVal) :
    ∀ (k m : ℕ),
      iExpNegTaylorFastAux P iy k m m.factorial (iPowNonneg P iy m) (iExpNegTaylorSum P iy m) =
        ((m + k).factorial, iPowNonneg P iy (m + k), iExpNegTaylorSum P iy (m + k))
  | 0, m => by simp [iExpNegTaylorFastAux]
  | k + 1, m => by
      have hstep : m + (k + 1) = (m + 1) + k := by omega
      rw [hstep]
      dsimp only [iExpNegTaylorFastAux]
      have hfact : (m + 1) * m.factorial = (m + 1).factorial := rfl
      have hpow : iMulNonneg P (iPowNonneg P iy m) iy = iPowNonneg P iy (m + 1) := rfl
      have hacc :
          (if m % 2 = 1 then
            iSub (iExpNegTaylorSum P iy m) (iDivNat (iPowNonneg P iy m) m.factorial)
           else
            iAdd (iExpNegTaylorSum P iy m) (iDivNat (iPowNonneg P iy m) m.factorial)) =
          iExpNegTaylorSum P iy (m + 1) := rfl
      rw [hfact, hpow, hacc]
      exact iExpNegTaylorFastAux_eq P iy k (m + 1)

theorem iExpNegTaylorFast_zero (P : ℕ) (iy : IVal) (N : ℕ) :
    iExpNegTaylorFastAux P iy N 0 1 (iOne P) iZero =
      (N.factorial, iPowNonneg P iy N, iExpNegTaylorSum P iy N) := by
  simpa only [Nat.zero_add, Nat.factorial_zero, iPowNonneg, iExpNegTaylorSum] using
    iExpNegTaylorFastAux_eq P iy N 0

/-- Certified enclosure of `exp(-x)` for `x ∈ ix` (`0 ≤ ix.lo`, `0 ≤ x`), returning `Option IVal`
(`none` if `x / 2^K` exceeds `1`). Uses `K = 11` (`2^11 = 2048`), Taylor order `N = 16`. -/
def iExpNeg (P : ℕ) (ix : IVal) (K : ℕ := 11) (N : ℕ := 16) : Option IVal :=
  if ix.lo == 0 && ix.hi == 0 then
    some (iOne P)
  else if N == 0 then
    none
  else
    let iy := iDivNat ix (Nat.pow 2 K)
    if iy.hi ≤ scaleInt P then
      let res := iExpNegTaylorFastAux P iy N 0 1 (iOne P) iZero
      let err := divCeil (res.2.1.hi * ((N + 1 : ℕ) : Int)) ((res.1 * N : ℕ) : Int)
      let base : IVal := ⟨max 0 (res.2.2.lo - err), res.2.2.hi + err⟩
      some (iSquareIter P K base)
    else
      none

theorem iExpNeg_sound {P K N : ℕ} {ix : IVal} {x : ℝ} {out : IVal}
    (hix0 : 0 ≤ ix.lo) (hx : 0 ≤ x) (hix : ix.Contains P x)
    (heq : iExpNeg P ix K N = some out) :
    0 ≤ out.lo ∧ out.Contains P (Real.exp (-x)) := by
  unfold iExpNeg at heq
  have h2K_eq : Nat.pow 2 K = 2 ^ K := rfl
  rw [h2K_eq] at heq
  by_cases hzero : (ix.lo == 0 && ix.hi == 0) = true
  · simp only [hzero, ↓reduceIte, Option.some.injEq] at heq
    subst heq
    have h1 : ix.lo = 0 ∧ ix.hi = 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hzero; exact hzero
    have hx0 : x = 0 := by
      have hSP : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
      have hlo := hix.1
      have hhi := hix.2
      rw [h1.1] at hlo
      rw [h1.2] at hhi
      push_cast at hlo hhi
      nlinarith
    subst hx0; simp only [neg_zero, Real.exp_zero]
    exact ⟨(scaleInt_pos P).le, contains_iOne P⟩
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at heq
    by_cases hN0 : (N == 0) = true
    · simp [hN0] at heq
    · simp only [hN0, Bool.false_eq_true, ↓reduceIte] at heq
      by_cases hle : (iDivNat ix (2 ^ K)).hi ≤ scaleInt P
      · simp only [hle, ↓reduceIte, Option.some.injEq] at heq
        rw [iExpNegTaylorFast_zero P (iDivNat ix (2 ^ K)) N] at heq
        dsimp only at heq
        subst heq
        have hN_pos : 0 < N := Nat.pos_of_ne_zero (by simpa using hN0)
        let iy := iDivNat ix (2 ^ K)
        let y : ℝ := x / ((2 ^ K : ℕ) : ℝ)
        have h2K_pos : 0 < 2 ^ K := Nat.pow_pos (by decide)
        have hy_nn : 0 ≤ y := div_nonneg hx (by positivity)
        have hiy0 : 0 ≤ iy.lo := iDivNat_lo_nonneg hix0 h2K_pos
        have hiy : iy.Contains P y := contains_iDivNat (2 ^ K) h2K_pos hix
        have hy_le1 : y ≤ 1 := by
          have hSP : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
          have hhi : (2 : ℝ) ^ P * y ≤ ((scaleInt P : Int) : ℝ) :=
            le_trans hiy.2 (by exact_mod_cast hle)
          rw [scaleInt_cast] at hhi
          nlinarith
        have habs_y : |-y| ≤ 1 := by rw [abs_neg, abs_of_nonneg hy_nn]; exact hy_le1
        have hbd := Real.exp_bound habs_y hN_pos
        rw [abs_neg, abs_of_nonneg hy_nn] at hbd
        have htSum := contains_iExpNegTaylorSum P hiy0 hy_nn hiy N
        have hyPowN := contains_iPowNonneg P hiy0 hy_nn hiy N
        let err : Int := divCeil ((iPowNonneg P iy N).hi * ((N + 1 : ℕ) : Int)) ((N.factorial * N : ℕ) : Int)
        have hden_pos : (0 : Int) < ((N.factorial * N : ℕ) : Int) := by
          exact_mod_cast Nat.mul_pos (Nat.factorial_pos N) hN_pos
        have hdenR_pos : (0 : ℝ) < ((N.factorial * N : ℕ) : ℝ) := by exact_mod_cast hden_pos
        have herr_ge : (2 : ℝ) ^ P * (y ^ N * ((N.succ : ℝ) / ((N.factorial : ℝ) * (N : ℝ)))) ≤ (err : ℝ) := by
          have h1 : (2 : ℝ) ^ P * y ^ N ≤ ((iPowNonneg P iy N).hi : ℝ) := hyPowN.2
          have h2 := le_divCeil_mul ((iPowNonneg P iy N).hi * ((N + 1 : ℕ) : Int)) hden_pos
          have h2R : (((iPowNonneg P iy N).hi : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤
              (err : ℝ) * ((N.factorial * N : ℕ) : ℝ) := by
            have : (((((iPowNonneg P iy N).hi * ((N + 1 : ℕ) : Int)) : Int) : ℝ)) ≤
                (((err * ((N.factorial * N : ℕ) : Int)) : Int) : ℝ) := by exact_mod_cast h2
            simpa [err, Int.cast_mul] using this
          have hrew : (2 : ℝ) ^ P * (y ^ N * ((N.succ : ℝ) / ((N.factorial : ℝ) * (N : ℝ)))) =
              (((2 : ℝ) ^ P * y ^ N) * ((N + 1 : ℕ) : ℝ)) / ((N.factorial * N : ℕ) : ℝ) := by
            push_cast; ring
          rw [hrew, div_le_iff₀ hdenR_pos]
          have hN1_nn : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by positivity
          calc ((2 : ℝ) ^ P * y ^ N) * ((N + 1 : ℕ) : ℝ)
              ≤ ((iPowNonneg P iy N).hi : ℝ) * ((N + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h1 hN1_nn
            _ ≤ (err : ℝ) * ((N.factorial * N : ℕ) : ℝ) := h2R
        let base : IVal := ⟨max 0 ((iExpNegTaylorSum P iy N).lo - err), (iExpNegTaylorSum P iy N).hi + err⟩
        have hbase0 : 0 ≤ base.lo := le_max_left 0 _
        have hbase : base.Contains P (Real.exp (-y)) := by
          have habs := abs_sub_le_iff.mp hbd
          have hSP_nn : (0 : ℝ) ≤ (2 : ℝ) ^ P := by positivity
          have hmul1 := mul_le_mul_of_nonneg_left habs.1 hSP_nn
          have hmul2 := mul_le_mul_of_nonneg_left habs.2 hSP_nn
          refine ⟨?_, ?_⟩
          · dsimp [base]
            rw [Int.cast_max, Int.cast_zero, Int.cast_sub]
            apply max_le
            · exact mul_nonneg hSP_nn (Real.exp_pos (-y)).le
            · linarith [htSum.1, herr_ge, hmul2]
          · dsimp [base]
            rw [Int.cast_add]
            linarith [htSum.2, herr_ge, hmul1]
        have hsq := contains_iSquareIter P K hbase0 (Real.exp_pos (-y)).le hbase
        have hexp_pow : (Real.exp (-y)) ^ (2 ^ K) = Real.exp (-x) := by
          rw [← Real.exp_nat_mul]
          congr 1
          dsimp [y]
          have h2K_ne : ((2 ^ K : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast at h2K_ne ⊢
          field_simp [h2K_ne]
        rw [hexp_pow] at hsq
        exact ⟨iSquareIter_lo_nonneg P K hbase0, hsq⟩
      · simp [hle] at heq

/-! ## Combined Subinterval Taylor Polynomial & Tail Checker -/

/-- Evaluate a list of polynomial coefficients `[c_0, c_1, ...]` as `∑ c_{k} * h^(m + k)`. -/
def evalPolyFrom : List ℝ → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | c :: cs, m, h => c * h ^ m + evalPolyFrom cs (m + 1) h

theorem evalPolyFrom_replicate_zero (h : ℝ) :
    ∀ (D m : ℕ), evalPolyFrom (List.replicate D 0) m h = 0
  | 0, _ => rfl
  | D + 1, m => by simp [List.replicate, evalPolyFrom, evalPolyFrom_replicate_zero h D (m + 1)]

theorem evalPolyFrom_zipWith_add (h : ℝ) :
    ∀ (cs1 cs2 : List ℝ) (m : ℕ), cs1.length = cs2.length →
      evalPolyFrom (List.zipWith (· + ·) cs1 cs2) m h =
        evalPolyFrom cs1 m h + evalPolyFrom cs2 m h
  | [], [], _, _ => by simp [evalPolyFrom]
  | _ :: _, [], _, hlen => by simp at hlen
  | [], _ :: _, _, hlen => by simp at hlen
  | c1 :: cs1, c2 :: cs2, m, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons, evalPolyFrom,
        evalPolyFrom_zipWith_add h cs1 cs2 (m + 1) hlen]
      ring

/-- Real Taylor coefficients `[A * expVal * (-lam)^m / m!]` for `m ∈ start .. start + count - 1`. -/
noncomputable def termPolyRealAux (A : Int) (lam expVal : ℝ) : ℕ → ℕ → List ℝ
  | 0, _ => []
  | count + 1, m =>
      ((A : ℝ) * (expVal * ((-lam) ^ m / (m.factorial : ℝ)))) ::
        termPolyRealAux A lam expVal count (m + 1)

theorem termPolyRealAux_length (A : Int) (lam expVal : ℝ) :
    ∀ (count m : ℕ), (termPolyRealAux A lam expVal count m).length = count
  | 0, _ => rfl
  | count + 1, m => by simp [termPolyRealAux, termPolyRealAux_length A lam expVal count (m + 1)]

theorem evalPolyFrom_termPolyRealAux (A : Int) (lam expVal h : ℝ) :
    ∀ (count m : ℕ),
      evalPolyFrom (termPolyRealAux A lam expVal count m) m h =
        ∑ k ∈ Finset.range count,
          (A : ℝ) * expVal * ((-lam * h) ^ (m + k) / ((m + k).factorial : ℝ))
  | 0, _ => by simp [termPolyRealAux, evalPolyFrom]
  | count + 1, m => by
      rw [Finset.sum_range_succ']
      simp only [termPolyRealAux, evalPolyFrom, add_zero,
        evalPolyFrom_termPolyRealAux A lam expVal h count (m + 1)]
      have h1 : (A : ℝ) * (expVal * ((-lam) ^ m / (m.factorial : ℝ))) * h ^ m =
          (A : ℝ) * expVal * ((-lam * h) ^ m / (m.factorial : ℝ)) := by
        rw [mul_pow]; ring
      have h2 : ∑ k ∈ Finset.range count,
            (A : ℝ) * expVal * ((-lam * h) ^ (m + 1 + k) / ((m + 1 + k).factorial : ℝ)) =
          ∑ k ∈ Finset.range count,
            (A : ℝ) * expVal * ((-lam * h) ^ (m + (k + 1)) / ((m + (k + 1)).factorial : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have : m + 1 + k = m + (k + 1) := by omega
        rw [this]
      rw [h1, h2]; ring

/-- Interval Taylor coefficients enclosing `termPolyRealAux A lam expVal count m`. -/
def termPolyIValAux (P : ℕ) (A : Int) (ilam iexp : IVal) : ℕ → ℕ → IVal → List IVal
  | 0, _, _ => []
  | count + 1, m, lamPow =>
      let base := iMulNonneg P iexp lamPow
      let scaled := iDivNat base m.factorial
      let signedA := if m % 2 = 0 then A else -A
      iScaleInt signedA scaled ::
        termPolyIValAux P A ilam iexp count (m + 1) (iMulNonneg P lamPow ilam)

theorem forall2_termPolyIValAux (P : ℕ) (A : Int) {ilam iexp : IVal} {lam expVal : ℝ}
    (hilam0 : 0 ≤ ilam.lo) (hiexp0 : 0 ≤ iexp.lo) (hlam : 0 ≤ lam) (hexp : 0 ≤ expVal)
    (hilam : ilam.Contains P lam) (hiexp : iexp.Contains P expVal) :
    ∀ (count m : ℕ) {lamPow : IVal},
      0 ≤ lamPow.lo → lamPow.Contains P (lam ^ m) →
      List.Forall₂ (IVal.Contains P)
        (termPolyIValAux P A ilam iexp count m lamPow)
        (termPolyRealAux A lam expVal count m)
  | 0, _, _, _, _ => List.Forall₂.nil
  | count + 1, m, lamPow, hlp0, hlp => by
      dsimp only [termPolyIValAux, termPolyRealAux]
      refine List.Forall₂.cons ?_ ?_
      · have hbase := contains_iMulNonneg hiexp0 hlp0 hexp (pow_nonneg hlam m) hiexp hlp
        have hscaled := contains_iDivNat m.factorial (Nat.factorial_pos m) hbase
        split_ifs with heven
        · have hpow : (-lam) ^ m = lam ^ m := by
            rcases Nat.even_iff.mpr heven with ⟨k, hk⟩
            rw [hk, neg_pow, Even.neg_one_pow ⟨k, rfl⟩, one_mul]
          rw [hpow, ← mul_div_assoc]
          exact contains_iScaleInt A hscaled
        · have hodd : m % 2 = 1 := by omega
          have hpow : (-lam) ^ m = -(lam ^ m) := by
            rcases Nat.odd_iff.mpr hodd with ⟨k, rfl⟩
            rw [neg_pow, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul]
          have hsc := contains_iScaleInt (-A) hscaled
          have hrew : ((-A : Int) : ℝ) * (expVal * lam ^ m / (m.factorial : ℝ)) =
              (A : ℝ) * (expVal * ((-lam) ^ m / (m.factorial : ℝ))) := by
            rw [hpow, Int.cast_neg]; ring
          rwa [hrew] at hsc
      · have hlp' := contains_iMulNonneg hlp0 hilam0 (pow_nonneg hlam m) hlam hlp hilam
        rw [← pow_succ] at hlp'
        exact forall2_termPolyIValAux P A hilam0 hiexp0 hlam hexp hilam hiexp count (m + 1)
          (iMulNonneg_lo_nonneg P hlp0 hilam0) hlp'

/-- Accumulate factored exponential terms `(diff_j, A_j)` on `[tc - δ, tc + δ]`. -/
def accumSubintervalTerms (P D : ℕ) (itc idelta : IVal) :
    List (ℚ × Int) → List IVal → Int → Option (List IVal × Int)
  | [], polyAcc, remAcc => some (polyAcc, remAcc)
  | (diff, A) :: rest, polyAcc, remAcc =>
      if diff == 0 then
        match polyAcc with
        | [] => none
        | p0 :: ps =>
            accumSubintervalTerms P D itc idelta rest (iAdd p0 (iFromInt P A) :: ps) remAcc
      else if diff < 0 then
        none
      else
        let ibeta := iOfRat P diff
        let ilam := iMulNonneg P (iPi P) ibeta
        let ix := iMulNonneg P ilam itc
        match iExpNeg P ix 11 16 with
        | none => none
        | some iexp =>
            let ilh := iMulNonneg P ilam idelta
            if ilh.hi ≤ scaleInt P then
              let tPoly := termPolyIValAux P A ilam iexp D 0 (iOne P)
              let polyAcc' := List.zipWith iAdd polyAcc tPoly
              let ilhPow := iPowNonneg P ilh D
              let eRem := (iMulNonneg P iexp ilhPow).hi
              let remJ := divCeil ((A.natAbs : Int) * eRem * ((D + 1 : ℕ) : Int))
                            ((D.factorial * D : ℕ) : Int)
              accumSubintervalTerms P D itc idelta rest polyAcc' (remAcc + remJ)
            else
              none

/-- Subtract triangle-inequality upper bounds `∑_{m ≥ 1} max(|P_m.lo|, |P_m.hi|) * δ^m` from `low`. -/
def subtractHigherOrderLoss (P : ℕ) (idelta : IVal) : List IVal → IVal → Int → Int
  | [], _, low => low
  | pm :: pms, delPow, low =>
      let mag : Int := max (pm.lo.natAbs : Int) (pm.hi.natAbs : Int)
      let loss := divCeil (mag * delPow.hi) (scaleInt P)
      subtractHigherOrderLoss P idelta pms (iMulNonneg P delPow idelta) (low - loss)

theorem subtractHigherOrderLoss_sound (P : ℕ) {idelta : IVal} {δ h : ℝ}
    (hid0 : 0 ≤ idelta.lo) (hδ : 0 ≤ δ) (hid : idelta.Contains P δ) (hh : |h| ≤ δ) :
    ∀ (pms : List IVal) (cms : List ℝ) (m : ℕ) (delPow : IVal) (low : Int),
      List.Forall₂ (IVal.Contains P) pms cms →
      0 ≤ delPow.lo →
      delPow.Contains P (δ ^ m) →
      ((subtractHigherOrderLoss P idelta pms delPow low : Int) : ℝ) ≤
        (low : ℝ) + (2 : ℝ) ^ P * evalPolyFrom cms m h
  | [], [], _, _, low, _, _, _ => by simp [subtractHigherOrderLoss, evalPolyFrom]
  | _ :: _, [], _, _, _, hfor, _, _ => by cases hfor
  | [], _ :: _, _, _, _, hfor, _, _ => by cases hfor
  | pm :: pms, cm :: cms, m, delPow, low, List.Forall₂.cons hpm hfor, hdp0, hdp => by
      dsimp only [subtractHigherOrderLoss, evalPolyFrom]
      let mag : Int := max (pm.lo.natAbs : Int) (pm.hi.natAbs : Int)
      let loss : Int := divCeil (mag * delPow.hi) (scaleInt P)
      have hih := subtractHigherOrderLoss_sound P hid0 hδ hid hh pms cms (m + 1)
        (iMulNonneg P delPow idelta) (low - loss) hfor
        (iMulNonneg_lo_nonneg P hdp0 hid0)
        (by rw [pow_succ]; exact contains_iMulNonneg hdp0 hid0 (pow_nonneg hδ m) hδ hdp hid)
      have habs_cm : (2 : ℝ) ^ P * |cm| ≤ (mag : ℝ) := by
        have hSP_nn : (0 : ℝ) ≤ (2 : ℝ) ^ P := by positivity
        rw [← abs_of_nonneg hSP_nn, ← abs_mul, abs_le]
        have h1 : -((pm.lo.natAbs : Int) : ℝ) ≤ (pm.lo : ℝ) := by
          have : -(pm.lo.natAbs : Int) ≤ pm.lo := by omega
          exact_mod_cast this
        have h2 : (pm.hi : ℝ) ≤ ((pm.hi.natAbs : Int) : ℝ) := by
          have : pm.hi ≤ (pm.hi.natAbs : Int) := by omega
          exact_mod_cast this
        have hm1_int : (pm.lo.natAbs : Int) ≤ mag := le_max_left (pm.lo.natAbs : Int) (pm.hi.natAbs : Int)
        have hm2_int : (pm.hi.natAbs : Int) ≤ mag := le_max_right (pm.lo.natAbs : Int) (pm.hi.natAbs : Int)
        have hm1 : ((pm.lo.natAbs : Int) : ℝ) ≤ (mag : ℝ) := Int.cast_le.mpr hm1_int
        have hm2 : ((pm.hi.natAbs : Int) : ℝ) ≤ (mag : ℝ) := Int.cast_le.mpr hm2_int
        exact ⟨by linarith [hpm.1], by linarith [hpm.2]⟩
      have hpow_le : |h ^ m| ≤ δ ^ m := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg h) hh m
      have hloss_ge : (2 : ℝ) ^ P * (|cm| * |h ^ m|) ≤ (loss : ℝ) := by
        have hSP_I := scaleInt_pos P
        have hSP : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
        have h1 : ((2 : ℝ) ^ P * |cm|) * ((2 : ℝ) ^ P * δ ^ m) ≤ (mag : ℝ) * (delPow.hi : ℝ) :=
          mul_le_mul habs_cm hdp.2 (by positivity) (by positivity)
        have h2 := le_divCeil_mul (mag * delPow.hi) hSP_I
        have h2R : (mag : ℝ) * (delPow.hi : ℝ) ≤ (loss : ℝ) * (2 : ℝ) ^ P := by
          have : (((mag * delPow.hi : Int)) : ℝ) ≤ (((loss * scaleInt P) : Int) : ℝ) := by
            exact_mod_cast h2
          simpa [loss, Int.cast_mul, scaleInt_cast] using this
        have h3 : (2 : ℝ) ^ P * (|cm| * |h ^ m|) * (2 : ℝ) ^ P ≤
            ((2 : ℝ) ^ P * |cm|) * ((2 : ℝ) ^ P * δ ^ m) := by
          have hcm_le : |cm| * |h ^ m| ≤ |cm| * δ ^ m :=
            mul_le_mul_of_nonneg_left hpow_le (abs_nonneg cm)
          calc (2 : ℝ) ^ P * (|cm| * |h ^ m|) * (2 : ℝ) ^ P
              = ((2 : ℝ) ^ P * (2 : ℝ) ^ P) * (|cm| * |h ^ m|) := by ring
            _ ≤ ((2 : ℝ) ^ P * (2 : ℝ) ^ P) * (|cm| * δ ^ m) :=
                mul_le_mul_of_nonneg_left hcm_le (by positivity)
            _ = ((2 : ℝ) ^ P * |cm|) * ((2 : ℝ) ^ P * δ ^ m) := by ring
        exact le_of_mul_le_mul_right (le_trans h3 (le_trans h1 h2R)) hSP
      have hterm_ge : -(loss : ℝ) ≤ (2 : ℝ) ^ P * (cm * h ^ m) := by
        have : -(|cm| * |h ^ m|) ≤ cm * h ^ m := by
          rw [← abs_mul]; exact neg_abs_le (cm * h ^ m)
        have hSP_nn : (0 : ℝ) ≤ (2 : ℝ) ^ P := by positivity
        nlinarith
      rw [Int.cast_sub] at hih
      linarith

/-- Real value of factored exponential list `∑ (diff, A), A * exp(-π * diff * t)`. -/
noncomputable def evalFactoredExpSum (fTerms : List (ℚ × Int)) (t : ℝ) : ℝ :=
  (fTerms.map fun p => (p.2 : ℝ) * Real.exp (-Real.pi * (p.1 : ℝ) * t)).sum

theorem forall2_zipWith_iAdd {P : ℕ} :
    ∀ {ivs1 ivs2 : List IVal} {cs1 cs2 : List ℝ},
      List.Forall₂ (IVal.Contains P) ivs1 cs1 →
      List.Forall₂ (IVal.Contains P) ivs2 cs2 →
      List.Forall₂ (IVal.Contains P) (List.zipWith iAdd ivs1 ivs2) (List.zipWith (· + ·) cs1 cs2)
  | _, _, _, _, List.Forall₂.nil, List.Forall₂.nil => List.Forall₂.nil
  | _, _, _, _, List.Forall₂.nil, List.Forall₂.cons _ _ => List.Forall₂.nil
  | _, _, _, _, List.Forall₂.cons _ _, List.Forall₂.nil => List.Forall₂.nil
  | _, _, _, _, List.Forall₂.cons h1 t1, List.Forall₂.cons h2 t2 =>
      List.Forall₂.cons (contains_iAdd h1 h2) (forall2_zipWith_iAdd t1 t2)

theorem forall2_replicate_iZero (P : ℕ) :
    ∀ D : ℕ, List.Forall₂ (IVal.Contains P) (List.replicate D iZero) (List.replicate D 0)
  | 0 => List.Forall₂.nil
  | D + 1 => List.Forall₂.cons (contains_iZero P) (forall2_replicate_iZero P D)

theorem accumSubintervalTerms_sound {P D : ℕ} (hD : 0 < D)
    {itc idelta : IVal} {tc δ h : ℝ}
    (hitc0 : 0 ≤ itc.lo) (hid0 : 0 ≤ idelta.lo)
    (htc : 0 ≤ tc) (hδ : 0 ≤ δ)
    (hitc : itc.Contains P tc) (hid : idelta.Contains P δ) (hh : |h| ≤ δ) :
    ∀ (fTerms : List (ℚ × Int)) (polyAcc : List IVal) (csAcc : List ℝ)
      (remAcc : Int) (polyOut : List IVal) (remOut : Int),
      csAcc.length = D →
      List.Forall₂ (IVal.Contains P) polyAcc csAcc →
      accumSubintervalTerms P D itc idelta fTerms polyAcc remAcc = some (polyOut, remOut) →
      ∃ csOut : List ℝ,
        csOut.length = D ∧
        List.Forall₂ (IVal.Contains P) polyOut csOut ∧
        (2 : ℝ) ^ P * |evalFactoredExpSum fTerms (tc + h) -
            (evalPolyFrom csOut 0 h - evalPolyFrom csAcc 0 h)| ≤
          ((remOut - remAcc : Int) : ℝ)
  | [], polyAcc, csAcc, remAcc, polyOut, remOut, hlen, hfor, heq => by
      simp only [accumSubintervalTerms, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨csAcc, hlen, hfor, ?_⟩
      simp [evalFactoredExpSum]
  | (diff, A) :: rest, polyAcc, csAcc, remAcc, polyOut, remOut, hlen, hfor, heq => by
      unfold accumSubintervalTerms at heq
      by_cases hdiff0 : (diff == 0) = true
      · simp only [hdiff0, ↓reduceIte] at heq
        have hdiff_eq : diff = 0 := by simpa using hdiff0
        subst hdiff_eq
        cases polyAcc with
        | nil => simp at heq
        | cons p0 ps =>
            cases hfor with
            | cons hp0 hfor_ps =>
                rename_i c0 cs
                have hlen' : ((c0 + (A : ℝ)) :: cs).length = D := by simpa using hlen
                have hfor' : List.Forall₂ (IVal.Contains P)
                    (iAdd p0 (iFromInt P A) :: ps) ((c0 + (A : ℝ)) :: cs) :=
                  List.Forall₂.cons (contains_iAdd hp0 (contains_iFromInt P A)) hfor_ps
                obtain ⟨csOut, hlenOut, hforOut, hremOut⟩ :=
                  accumSubintervalTerms_sound hD hitc0 hid0 htc hδ hitc hid hh
                    rest _ _ remAcc polyOut remOut hlen' hfor' heq
                refine ⟨csOut, hlenOut, hforOut, ?_⟩
                have hhead : evalFactoredExpSum ((0, A) :: rest) (tc + h) =
                    (A : ℝ) + evalFactoredExpSum rest (tc + h) := by
                  simp [evalFactoredExpSum]
                have hpoly : evalPolyFrom ((c0 + (A : ℝ)) :: cs) 0 h =
                    (A : ℝ) + evalPolyFrom (c0 :: cs) 0 h := by
                  simp [evalPolyFrom]; ring
                have heq_diff : evalFactoredExpSum ((0, A) :: rest) (tc + h) -
                      (evalPolyFrom csOut 0 h - evalPolyFrom (c0 :: cs) 0 h) =
                    evalFactoredExpSum rest (tc + h) -
                      (evalPolyFrom csOut 0 h - evalPolyFrom ((c0 + (A : ℝ)) :: cs) 0 h) := by
                  rw [hhead, hpoly]; ring
                rwa [heq_diff]
      · simp only [hdiff0, Bool.false_eq_true, ↓reduceIte] at heq
        by_cases hdiff_neg : diff < 0
        · simp [hdiff_neg] at heq
        · simp only [hdiff_neg, ↓reduceIte] at heq
          have hdiff_nn : 0 ≤ diff := le_of_not_gt hdiff_neg
          let ibeta := iOfRat P diff
          let ilam := iMulNonneg P (iPi P) ibeta
          let ix := iMulNonneg P ilam itc
          have hibeta0 : 0 ≤ ibeta.lo := iOfRat_lo_nonneg P hdiff_nn
          have hilam0 : 0 ≤ ilam.lo := iMulNonneg_lo_nonneg P (iPi_lo_nonneg P) hibeta0
          have hix0 : 0 ≤ ix.lo := iMulNonneg_lo_nonneg P hilam0 hitc0
          let lam : ℝ := Real.pi * (diff : ℝ)
          have hlam_nn : 0 ≤ lam := mul_nonneg Real.pi_pos.le (by exact_mod_cast hdiff_nn)
          have hilam : ilam.Contains P lam :=
            contains_iMulNonneg (iPi_lo_nonneg P) hibeta0 Real.pi_pos.le
              (by exact_mod_cast hdiff_nn) (contains_iPi P) (contains_iOfRat P diff)
          have hix : ix.Contains P (lam * tc) :=
            contains_iMulNonneg hilam0 hitc0 hlam_nn htc hilam hitc
          cases hexp_eq : iExpNeg P ix 11 16 with
          | none =>
              have hexp_eq' : iExpNeg P (iMulNonneg P (iMulNonneg P (iPi P) (iOfRat P diff)) itc) 11 16 = none := hexp_eq
              simp [hexp_eq'] at heq
          | some iexp =>
              have hexp_eq' : iExpNeg P (iMulNonneg P (iMulNonneg P (iPi P) (iOfRat P diff)) itc) 11 16 = some iexp := hexp_eq
              simp only [hexp_eq'] at heq
              by_cases hilh_le : (iMulNonneg P (iMulNonneg P (iPi P) (iOfRat P diff)) idelta).hi ≤ scaleInt P
              · simp only [hilh_le, ↓reduceIte] at heq
                obtain ⟨hiexp0, hiexp⟩ := iExpNeg_sound hix0 (mul_nonneg hlam_nn htc) hix hexp_eq
                let ilh := iMulNonneg P ilam idelta
                have hilh0 : 0 ≤ ilh.lo := iMulNonneg_lo_nonneg P hilam0 hid0
                have hilh : ilh.Contains P (lam * δ) :=
                  contains_iMulNonneg hilam0 hid0 hlam_nn hδ hilam hid
                have hlam_del_le1 : lam * δ ≤ 1 := by
                  have hSP : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
                  have h1 : (2 : ℝ) ^ P * (lam * δ) ≤ ((scaleInt P : Int) : ℝ) :=
                    le_trans hilh.2 (by exact_mod_cast hilh_le)
                  rw [scaleInt_cast] at h1
                  nlinarith
                have habs_lh : |-lam * h| ≤ 1 := by
                  rw [abs_mul, abs_neg, abs_of_nonneg hlam_nn]
                  exact le_trans (mul_le_mul_of_nonneg_left hh hlam_nn) hlam_del_le1
                let expVal : ℝ := Real.exp (-(lam * tc))
                have hexpVal_nn : 0 ≤ expVal := (Real.exp_pos _).le
                let tReal := termPolyRealAux A lam expVal D 0
                let tPoly := termPolyIValAux P A ilam iexp D 0 (iOne P)
                have htReal_len : tReal.length = D := termPolyRealAux_length A lam expVal D 0
                have htFor : List.Forall₂ (IVal.Contains P) tPoly tReal :=
                  forall2_termPolyIValAux P A hilam0 hiexp0 hlam_nn hexpVal_nn hilam hiexp
                    D 0 (scaleInt_pos P).le (by simpa using contains_iOne P)
                let csAcc' := List.zipWith (· + ·) csAcc tReal
                have hlen' : csAcc'.length = D := by
                  simp [csAcc', List.length_zipWith, hlen, htReal_len]
                have hfor' : List.Forall₂ (IVal.Contains P) (List.zipWith iAdd polyAcc tPoly) csAcc' :=
                  forall2_zipWith_iAdd hfor htFor
                let remJ : Int := divCeil ((A.natAbs : Int) * (iMulNonneg P iexp (iPowNonneg P ilh D)).hi * ((D + 1 : ℕ) : Int))
                                    ((D.factorial * D : ℕ) : Int)
                obtain ⟨csOut, hlenOut, hforOut, hremOut⟩ :=
                  accumSubintervalTerms_sound hD hitc0 hid0 htc hδ hitc hid hh
                    rest (List.zipWith iAdd polyAcc tPoly) csAcc' (remAcc + remJ) polyOut remOut hlen' hfor' heq
                refine ⟨csOut, hlenOut, hforOut, ?_⟩
                have hbd := Real.exp_bound habs_lh hD
                have hlh_le : |-lam * h| ^ D ≤ (lam * δ) ^ D := by
                  rw [abs_mul, abs_neg, abs_of_nonneg hlam_nn]
                  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hh hlam_nn) D
                have hpoly_add : evalPolyFrom csAcc' 0 h = evalPolyFrom csAcc 0 h + evalPolyFrom tReal 0 h :=
                  evalPolyFrom_zipWith_add h csAcc tReal 0 (hlen.trans htReal_len.symm)
                have htReal_eval : evalPolyFrom tReal 0 h =
                    (A : ℝ) * expVal * (∑ k ∈ Finset.range D, (-lam * h) ^ k / (k.factorial : ℝ)) := by
                  rw [evalPolyFrom_termPolyRealAux, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  simp [zero_add]
                have hexp_split : (A : ℝ) * Real.exp (-Real.pi * (diff : ℝ) * (tc + h)) =
                    (A : ℝ) * expVal * Real.exp (-lam * h) := by
                  dsimp [expVal, lam]
                  rw [mul_assoc (A : ℝ), ← Real.exp_add]
                  congr 2; ring
                have hhead_err : |(A : ℝ) * Real.exp (-Real.pi * (diff : ℝ) * (tc + h)) - evalPolyFrom tReal 0 h| ≤
                    ((A.natAbs : Int) : ℝ) * (expVal * (lam * δ) ^ D) * ((D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ))) := by
                  rw [hexp_split, htReal_eval, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hexpVal_nn]
                  have hA_abs : |(A : ℝ)| = ((A.natAbs : Int) : ℝ) := by
                    rw [← Int.cast_abs, Int.abs_eq_natAbs]
                  rw [hA_abs]
                  have hfac_nn : (0 : ℝ) ≤ (D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ)) := by positivity
                  calc ((A.natAbs : Int) : ℝ) * expVal * |Real.exp (-lam * h) - ∑ k ∈ Finset.range D, (-lam * h) ^ k / (k.factorial : ℝ)|
                      ≤ ((A.natAbs : Int) : ℝ) * expVal * (|-lam * h| ^ D * ((D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ)))) :=
                        mul_le_mul_of_nonneg_left hbd (by positivity)
                    _ ≤ ((A.natAbs : Int) : ℝ) * expVal * ((lam * δ) ^ D * ((D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ)))) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlh_le hfac_nn) (by positivity)
                    _ = ((A.natAbs : Int) : ℝ) * (expVal * (lam * δ) ^ D) * ((D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ))) := by
                        ring
                have hremJ_ge : (2 : ℝ) ^ P * (((A.natAbs : Int) : ℝ) * (expVal * (lam * δ) ^ D) *
                    ((D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ)))) ≤ (remJ : ℝ) := by
                  have hilhPow := contains_iPowNonneg P hilh0 (mul_nonneg hlam_nn hδ) hilh D
                  have heRem := contains_iMulNonneg hiexp0 (iPowNonneg_lo_nonneg P hilh0 D)
                    hexpVal_nn (pow_nonneg (mul_nonneg hlam_nn hδ) D) hiexp hilhPow
                  have hdenI : (0 : Int) < ((D.factorial * D : ℕ) : Int) := by
                    exact_mod_cast Nat.mul_pos (Nat.factorial_pos D) hD
                  have hdenR : (0 : ℝ) < ((D.factorial * D : ℕ) : ℝ) := by exact_mod_cast hdenI
                  have hceil := le_divCeil_mul ((A.natAbs : Int) * (iMulNonneg P iexp (iPowNonneg P ilh D)).hi * ((D + 1 : ℕ) : Int)) hdenI
                  have hceilR : ((A.natAbs : Int) : ℝ) * ((iMulNonneg P iexp (iPowNonneg P ilh D)).hi : ℝ) * ((D + 1 : ℕ) : ℝ) ≤
                      (remJ : ℝ) * ((D.factorial * D : ℕ) : ℝ) := by
                    have hI : (A.natAbs : Int) * (iMulNonneg P iexp (iPowNonneg P ilh D)).hi * ((D + 1 : ℕ) : Int) ≤
                        remJ * ((D.factorial * D : ℕ) : Int) := hceil
                    have hR := (Int.cast_le (R := ℝ)).mpr hI
                    simpa only [Int.cast_mul, Int.cast_natCast] using hR
                  have hrew : (2 : ℝ) ^ P * (((A.natAbs : Int) : ℝ) * (expVal * (lam * δ) ^ D) *
                      ((D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ)))) =
                      (((A.natAbs : Int) : ℝ) * ((2 : ℝ) ^ P * (expVal * (lam * δ) ^ D)) * ((D + 1 : ℕ) : ℝ)) /
                        ((D.factorial * D : ℕ) : ℝ) := by
                    push_cast; ring
                  rw [hrew, div_le_iff₀ hdenR]
                  calc ((A.natAbs : Int) : ℝ) * ((2 : ℝ) ^ P * (expVal * (lam * δ) ^ D)) * ((D + 1 : ℕ) : ℝ)
                      ≤ ((A.natAbs : Int) : ℝ) * ((iMulNonneg P iexp (iPowNonneg P ilh D)).hi : ℝ) * ((D + 1 : ℕ) : ℝ) :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heRem.2 (by positivity)) (by positivity)
                    _ ≤ (remJ : ℝ) * ((D.factorial * D : ℕ) : ℝ) := hceilR
                have hsplit_sum : evalFactoredExpSum ((diff, A) :: rest) (tc + h) -
                      (evalPolyFrom csOut 0 h - evalPolyFrom csAcc 0 h) =
                    ((A : ℝ) * Real.exp (-Real.pi * (diff : ℝ) * (tc + h)) - evalPolyFrom tReal 0 h) +
                    (evalFactoredExpSum rest (tc + h) - (evalPolyFrom csOut 0 h - evalPolyFrom csAcc' 0 h)) := by
                  simp only [evalFactoredExpSum, List.map_cons, List.sum_cons, hpoly_add]; ring
                rw [hsplit_sum]
                have htri := abs_add_le
                  ((A : ℝ) * Real.exp (-Real.pi * (diff : ℝ) * (tc + h)) - evalPolyFrom tReal 0 h)
                  (evalFactoredExpSum rest (tc + h) - (evalPolyFrom csOut 0 h - evalPolyFrom csAcc' 0 h))
                have hSP_nn : (0 : ℝ) ≤ (2 : ℝ) ^ P := by positivity
                have hrem_split : ((remOut - remAcc : Int) : ℝ) =
                    (remJ : ℝ) + ((remOut - (remAcc + remJ) : Int) : ℝ) := by
                  push_cast; ring
                rw [hrem_split]
                nlinarith [mul_le_mul_of_nonneg_left htri hSP_nn,
                           mul_le_mul_of_nonneg_left hhead_err hSP_nn]
              · simp [hilh_le] at heq

/-- Decidable check that `0 ≤ evalFactoredExpSum fTerms t` for all `t ∈ [tc - δ, tc + δ]`. -/
def checkFactoredSubinterval (P D : ℕ) (fTerms : List (ℚ × Int)) (tc δ : ℚ) : Bool :=
  if tc < 0 || δ < 0 || D == 0 then
    false
  else
    let itc := iOfRat P tc
    let idelta := iOfRat P δ
    match accumSubintervalTerms P D itc idelta fTerms (List.replicate D iZero) 0 with
    | none => false
    | some (polyOut, remOut) =>
        match polyOut with
        | [] => false
        | p0 :: pms =>
            let finalLow := subtractHigherOrderLoss P idelta pms idelta (p0.lo - remOut)
            decide (0 ≤ finalLow)

theorem checkFactoredSubinterval_sound {P D : ℕ} {fTerms : List (ℚ × Int)} {tc δ : ℚ}
    (hok : checkFactoredSubinterval P D fTerms tc δ = true)
    {t : ℝ} (ht_lo : ((tc - δ : ℚ) : ℝ) ≤ t) (ht_hi : t ≤ ((tc + δ : ℚ) : ℝ)) :
    0 ≤ evalFactoredExpSum fTerms t := by
  unfold checkFactoredSubinterval at hok
  by_cases hbad : (decide (tc < 0) || decide (δ < 0) || D == 0) = true
  · simp [hbad] at hok
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hbad
    have htc_nn : 0 ≤ tc := le_of_not_gt hbad.1.1
    have hδ_nn : 0 ≤ δ := le_of_not_gt hbad.1.2
    have hD_pos : 0 < D := Nat.pos_of_ne_zero hbad.2
    let itc := iOfRat P tc
    let idelta := iOfRat P δ
    cases hacc : accumSubintervalTerms P D itc idelta fTerms (List.replicate D iZero) 0 with
    | none => simp [itc, idelta, hacc] at hok
    | some pr =>
        rcases pr with ⟨polyOut, remOut⟩
        simp only [itc, idelta, hacc] at hok
        cases polyOut with
        | nil => simp at hok
        | cons p0 pms =>
            simp only [decide_eq_true_eq] at hok
            let h : ℝ := t - (tc : ℝ)
            have hth : t = (tc : ℝ) + h := by dsimp [h]; ring
            have hh_abs : |h| ≤ (δ : ℝ) := by
              rw [abs_le]
              push_cast at ht_lo ht_hi
              exact ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
            obtain ⟨csOut, hlenOut, hforOut, hrem⟩ :=
              accumSubintervalTerms_sound hD_pos (iOfRat_lo_nonneg P htc_nn) (iOfRat_lo_nonneg P hδ_nn)
                (by exact_mod_cast htc_nn) (by exact_mod_cast hδ_nn)
                (contains_iOfRat P tc) (contains_iOfRat P δ) hh_abs
                fTerms (List.replicate D iZero) (List.replicate D 0) 0 (p0 :: pms) remOut
                (List.length_replicate) (forall2_replicate_iZero P D) hacc
            rw [evalPolyFrom_replicate_zero, sub_zero, sub_zero] at hrem
            cases hforOut with
            | cons hp0 hfor_pms =>
                rename_i c0 cms
                have hloss := subtractHigherOrderLoss_sound P (iOfRat_lo_nonneg P hδ_nn)
                  (by exact_mod_cast hδ_nn) (contains_iOfRat P δ) hh_abs
                  pms cms 1 idelta (p0.lo - remOut) hfor_pms
                  (iOfRat_lo_nonneg P hδ_nn) (by simpa using contains_iOfRat P δ)
                have hpoly_split : evalPolyFrom (c0 :: cms) 0 h = c0 + evalPolyFrom cms 1 h := by
                  simp [evalPolyFrom]
                have hSP : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
                have hdiff_le : evalPolyFrom (c0 :: cms) 0 h - evalFactoredExpSum fTerms ((tc : ℝ) + h) ≤
                    |evalFactoredExpSum fTerms ((tc : ℝ) + h) - evalPolyFrom (c0 :: cms) 0 h| := by
                  rw [abs_sub_comm]; exact le_abs_self _
                have hmul : (2 : ℝ) ^ P * (evalPolyFrom (c0 :: cms) 0 h - evalFactoredExpSum fTerms ((tc : ℝ) + h)) ≤ (remOut : ℝ) :=
                  le_trans (mul_le_mul_of_nonneg_left hdiff_le hSP.le) hrem
                have h0R : (0 : ℝ) ≤ ((subtractHigherOrderLoss P idelta pms idelta (p0.lo - remOut) : Int) : ℝ) := by
                  exact_mod_cast hok
                rw [Int.cast_sub] at hloss
                rw [hth]
                have : 0 ≤ (2 : ℝ) ^ P * evalFactoredExpSum fTerms ((tc : ℝ) + h) := by
                  rw [hpoly_split] at hmul
                  linarith [hp0.1, hloss, h0R, hmul]
                exact nonneg_of_mul_nonneg_right this hSP

/-! ## Chained Cover of `[t0, tTail]` and Asymptotic Tail `[tTail, ∞)` -/

/-- Decidable check that a list of `(tc, δ)` intervals continuously covers `[curLo, tTail]`
and satisfies `checkFactoredSubinterval` on every piece. -/
def checkFactoredCover (P D : ℕ) (fTerms : List (ℚ × Int)) :
    ℚ → ℚ → List (ℚ × ℚ) → Bool
  | curLo, tTail, [] => decide (tTail ≤ curLo)
  | curLo, tTail, (tc, δ) :: rest =>
      decide (tc - δ ≤ curLo) &&
      checkFactoredSubinterval P D fTerms tc δ &&
      checkFactoredCover P D fTerms (tc + δ) tTail rest

theorem checkFactoredCover_sound {P D : ℕ} {fTerms : List (ℚ × Int)} :
    ∀ {curLo tTail : ℚ} {cov : List (ℚ × ℚ)},
      checkFactoredCover P D fTerms curLo tTail cov = true →
      ∀ t : ℝ, (curLo : ℝ) ≤ t → t < (tTail : ℝ) → 0 ≤ evalFactoredExpSum fTerms t
  | curLo, tTail, [], hok, t, hlo, hlt => by
      simp only [checkFactoredCover, decide_eq_true_eq] at hok
      have hR : (tTail : ℝ) ≤ (curLo : ℝ) := by exact_mod_cast hok
      linarith
  | curLo, tTail, (tc, δ) :: rest, hok, t, hlo, hlt => by
      simp only [checkFactoredCover, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨hgap, hsub⟩, hrest⟩
      by_cases ht_seg : t ≤ ((tc + δ : ℚ) : ℝ)
      · have hgapR : ((tc - δ : ℚ) : ℝ) ≤ (curLo : ℝ) := by exact_mod_cast hgap
        exact checkFactoredSubinterval_sound hsub (le_trans hgapR hlo) ht_seg
      · push Not at ht_seg
        exact checkFactoredCover_sound hrest t ht_seg.le hlt

/-- Tail accumulator for negative terms `A < 0` at `t ≥ tTail ≥ 0`. -/
def accumTailNeg (P : ℕ) (itTail : IVal) : List (ℚ × Int) → Int → Option Int
  | [], acc => some acc
  | (diff, A) :: rest, acc =>
      if diff < 0 then
        none
      else if 0 ≤ A then
        accumTailNeg P itTail rest acc
      else
        let ilam := iMulNonneg P (iPi P) (iOfRat P diff)
        match iExpNeg P (iMulNonneg P ilam itTail) 11 16 with
        | none => none
        | some iexp => accumTailNeg P itTail rest (acc + A * iexp.hi)

theorem accumTailNeg_sound {P : ℕ} {itTail : IVal} {tTail t : ℝ}
    (hit0 : 0 ≤ itTail.lo) (htTail_nn : 0 ≤ tTail)
    (hit : itTail.Contains P tTail) (ht : tTail ≤ t) :
    ∀ (rest : List (ℚ × Int)) (acc out : Int),
      accumTailNeg P itTail rest acc = some out →
      (out : ℝ) ≤ (acc : ℝ) + (2 : ℝ) ^ P * evalFactoredExpSum rest t
  | [], acc, out, heq => by
      simp only [accumTailNeg, Option.some.injEq] at heq; subst heq
      simp [evalFactoredExpSum]
  | (diff, A) :: rest, acc, out, heq => by
      unfold accumTailNeg at heq
      by_cases hneg : diff < 0
      · simp [hneg] at heq
      · simp only [hneg, ↓reduceIte] at heq
        by_cases hAnn : 0 ≤ A
        · simp only [hAnn, ↓reduceIte] at heq
          have hih := accumTailNeg_sound hit0 htTail_nn hit ht rest acc out heq
          have hterm_nn : 0 ≤ (2 : ℝ) ^ P * ((A : ℝ) * Real.exp (-Real.pi * (diff : ℝ) * t)) :=
            mul_nonneg (by positivity) (mul_nonneg (by exact_mod_cast hAnn) (Real.exp_pos _).le)
          have hcons : evalFactoredExpSum ((diff, A) :: rest) t =
              (A : ℝ) * Real.exp (-Real.pi * (diff : ℝ) * t) + evalFactoredExpSum rest t := by
            simp [evalFactoredExpSum]
          rw [hcons, mul_add]
          linarith
        · simp only [hAnn, ↓reduceIte] at heq
          push Not at hneg hAnn
          let ilam := iMulNonneg P (iPi P) (iOfRat P diff)
          have hilam0 : 0 ≤ ilam.lo :=
            iMulNonneg_lo_nonneg P (iPi_lo_nonneg P) (iOfRat_lo_nonneg P hneg)
          have hilam : ilam.Contains P (Real.pi * (diff : ℝ)) :=
            contains_iMulNonneg (iPi_lo_nonneg P) (iOfRat_lo_nonneg P hneg)
              Real.pi_pos.le (by exact_mod_cast hneg) (contains_iPi P) (contains_iOfRat P diff)
          have hlam_nn : 0 ≤ Real.pi * (diff : ℝ) :=
            mul_nonneg Real.pi_pos.le (by exact_mod_cast hneg)
          cases hexp_eq : iExpNeg P (iMulNonneg P ilam itTail) 11 16 with
          | none =>
              have hexp_eq' : iExpNeg P (iMulNonneg P (iMulNonneg P (iPi P) (iOfRat P diff)) itTail) 11 16 = none := hexp_eq
              simp [hexp_eq'] at heq
          | some iexp =>
              have hexp_eq' : iExpNeg P (iMulNonneg P (iMulNonneg P (iPi P) (iOfRat P diff)) itTail) 11 16 = some iexp := hexp_eq
              simp only [hexp_eq'] at heq
              obtain ⟨_, hiexp⟩ := iExpNeg_sound
                (iMulNonneg_lo_nonneg P hilam0 hit0) (mul_nonneg hlam_nn htTail_nn)
                (contains_iMulNonneg hilam0 hit0 hlam_nn htTail_nn hilam hit) hexp_eq
              have hih := accumTailNeg_sound hit0 htTail_nn hit ht rest (acc + A * iexp.hi) out heq
              have hexp_mono : Real.exp (-Real.pi * (diff : ℝ) * t) ≤
                  Real.exp (-(Real.pi * (diff : ℝ) * tTail)) := by
                apply Real.exp_le_exp.mpr
                nlinarith
              have hSP_nn : (0 : ℝ) ≤ (2 : ℝ) ^ P := by positivity
              have hexp_hi : (2 : ℝ) ^ P * Real.exp (-Real.pi * (diff : ℝ) * t) ≤ (iexp.hi : ℝ) :=
                le_trans (mul_le_mul_of_nonneg_left hexp_mono hSP_nn) hiexp.2
              have hAR_neg : (A : ℝ) ≤ 0 := by exact_mod_cast hAnn.le
              have hterm_ge : (A : ℝ) * (iexp.hi : ℝ) ≤
                  (2 : ℝ) ^ P * ((A : ℝ) * Real.exp (-Real.pi * (diff : ℝ) * t)) := by
                have := mul_le_mul_of_nonpos_left hexp_hi hAR_neg
                linarith
              rw [Int.cast_add, Int.cast_mul] at hih
              have hcons : evalFactoredExpSum ((diff, A) :: rest) t =
                  (A : ℝ) * Real.exp (-Real.pi * (diff : ℝ) * t) + evalFactoredExpSum rest t := by
                simp [evalFactoredExpSum]
              rw [hcons, mul_add]
              linarith

/-- Decidable asymptotic tail check `∀ t ≥ tTail, 0 ≤ evalFactoredExpSum ((0, A0) :: rest) t`. -/
def checkFactoredTail (P : ℕ) (fTerms : List (ℚ × Int)) (tTail : ℚ) : Bool :=
  if tTail < 0 then
    false
  else
    match fTerms with
    | [] => true
    | (d0, A0) :: rest =>
        if d0 != 0 || A0 ≤ 0 then
          false
        else
          match accumTailNeg P (iOfRat P tTail) rest (A0 * scaleInt P) with
          | none => false
          | some out => decide (0 ≤ out)

theorem checkFactoredTail_sound {P : ℕ} {fTerms : List (ℚ × Int)} {tTail : ℚ}
    (hok : checkFactoredTail P fTerms tTail = true)
    {t : ℝ} (ht : (tTail : ℝ) ≤ t) :
    0 ≤ evalFactoredExpSum fTerms t := by
  unfold checkFactoredTail at hok
  by_cases htneg : tTail < 0
  · simp [htneg] at hok
  · simp only [htneg, ↓reduceIte] at hok
    have htTail_nn : 0 ≤ tTail := le_of_not_gt htneg
    cases fTerms with
    | nil => simp [evalFactoredExpSum]
    | cons hd rest =>
        rcases hd with ⟨d0, A0⟩
        dsimp only at hok
        by_cases hbad : (d0 != 0 || decide (A0 ≤ 0)) = true
        · simp [hbad] at hok
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok
          simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff, not_le] at hbad
          rcases hbad with ⟨rfl, hA0_pos⟩
          cases hacc : accumTailNeg P (iOfRat P tTail) rest (A0 * scaleInt P) with
          | none => simp [hacc] at hok
          | some out =>
              simp only [hacc, decide_eq_true_eq] at hok
              have htail := accumTailNeg_sound (iOfRat_lo_nonneg P htTail_nn)
                (by exact_mod_cast htTail_nn) (contains_iOfRat P tTail) ht
                rest (A0 * scaleInt P) out hacc
              have hout_nn : (0 : ℝ) ≤ (out : ℝ) := by exact_mod_cast hok
              rw [Int.cast_mul, scaleInt_cast] at htail
              have hhead : evalFactoredExpSum ((0, A0) :: rest) t =
                  (A0 : ℝ) + evalFactoredExpSum rest t := by
                simp [evalFactoredExpSum]
              rw [hhead]
              have hSP : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
              have : 0 ≤ (2 : ℝ) ^ P * ((A0 : ℝ) + evalFactoredExpSum rest t) := by
                linarith
              exact nonneg_of_mul_nonneg_right this hSP

/-- Top-level kernel-decidable half-line certificate for `∀ t ≥ t0, 0 ≤ evalFactoredExpSum fTerms t`. -/
def verifyFactoredHalfLine (P D : ℕ) (fTerms : List (ℚ × Int))
    (t0 tTail : ℚ) (cov : List (ℚ × ℚ)) : Bool :=
  checkFactoredCover P D fTerms t0 tTail cov &&
  checkFactoredTail P fTerms tTail

theorem verifyFactoredHalfLine_sound {P D : ℕ} {fTerms : List (ℚ × Int)}
    {t0 tTail : ℚ} {cov : List (ℚ × ℚ)}
    (hok : verifyFactoredHalfLine P D fTerms t0 tTail cov = true) :
    ∀ t : ℝ, (t0 : ℝ) ≤ t → 0 ≤ evalFactoredExpSum fTerms t := by
  simp only [verifyFactoredHalfLine, Bool.and_eq_true] at hok
  intro t ht
  by_cases hlt : t < (tTail : ℝ)
  · exact checkFactoredCover_sound hok.1 t ht hlt
  · push Not at hlt
    exact checkFactoredTail_sound hok.2 hlt

/-- Unfactored bridge: if `fTerms = terms.map (fun (β, A) => (β - β0, A))`,
then `evalExpSum = exp(-π * β0 * t) * evalFactoredExpSum fTerms t`. -/
theorem evalFactoredExpSum_mul_exp (β0 : ℚ) (fTerms : List (ℚ × Int)) (t : ℝ) :
    Real.exp (-Real.pi * (β0 : ℝ) * t) * evalFactoredExpSum fTerms t =
      (fTerms.map fun p => (p.2 : ℝ) * Real.exp (-Real.pi * ((p.1 + β0 : ℚ) : ℝ) * t)).sum := by
  induction fTerms with
  | nil => simp [evalFactoredExpSum]
  | cons hd tl ih =>
      rcases hd with ⟨d, A⟩
      simp only [evalFactoredExpSum, List.map_cons, List.sum_cons, mul_add] at ih ⊢
      rw [ih]
      congr 1
      rw [← mul_assoc, mul_comm (Real.exp _) (A : ℝ), mul_assoc, ← Real.exp_add]
      congr 2
      push_cast; ring

/-! ## Pure-`Int` Fraction (`Int × Int`) Kernel-Decidable Layer (Zero `ℚ` Typeclasses) -/

/-- Unreduced integer fraction `(num, den)` representing `(num : ℝ) / (den : ℝ)`,
avoiding `ℚ` `Field` division inside `by decide`. -/
abbrev Frac := Int × Int

noncomputable def fracVal (q : Frac) : ℝ := (q.1 : ℝ) / (q.2 : ℝ)

def iOfFrac (P : ℕ) (q : Frac) : IVal :=
  ⟨divFloor (q.1 * scaleInt P) q.2,
   divCeil  (q.1 * scaleInt P) q.2⟩

theorem contains_iOfFrac (P : ℕ) (q : Frac) (hden : 0 < q.2) :
    (iOfFrac P q).Contains P (fracVal q) := by
  have hdenR : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hden
  have hlo := divFloor_mul_le (q.1 * scaleInt P) hden
  have hhi := le_divCeil_mul (q.1 * scaleInt P) hden
  have hloR : (((iOfFrac P q).lo : Int) : ℝ) * (q.2 : ℝ) ≤ (q.1 : ℝ) * (2 : ℝ) ^ P := by
    have hR := (Int.cast_le (R := ℝ)).mpr hlo
    simpa [iOfFrac, Int.cast_mul, scaleInt_cast] using hR
  have hhiR : (q.1 : ℝ) * (2 : ℝ) ^ P ≤ (((iOfFrac P q).hi : Int) : ℝ) * (q.2 : ℝ) := by
    have hR := (Int.cast_le (R := ℝ)).mpr hhi
    simpa [iOfFrac, Int.cast_mul, scaleInt_cast] using hR
  have hq : (2 : ℝ) ^ P * fracVal q = ((q.1 : ℝ) * (2 : ℝ) ^ P) / (q.2 : ℝ) := by
    unfold fracVal; ring
  refine ⟨?_, ?_⟩ <;> rw [hq]
  · exact (le_div_iff₀ hdenR).mpr hloR
  · exact (div_le_iff₀ hdenR).mpr hhiR

theorem iOfFrac_lo_nonneg (P : ℕ) {q : Frac} (hnum : 0 ≤ q.1) (hden : 0 < q.2) :
    0 ≤ (iOfFrac P q).lo :=
  divFloor_nonneg (mul_nonneg hnum (scaleInt_pos P).le) hden

def fracLe (a b : Frac) : Bool :=
  decide (0 < a.2) && decide (0 < b.2) && decide (a.1 * b.2 ≤ b.1 * a.2)

theorem fracLe_sound {a b : Frac} (h : fracLe a b = true) : fracVal a ≤ fracVal b := by
  simp only [fracLe, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨ha, hb⟩, hmul⟩
  have haR : (0 : ℝ) < (a.2 : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b.2 : ℝ) := by exact_mod_cast hb
  unfold fracVal
  rw [div_le_div_iff₀ haR hbR]
  have hR := (Int.cast_le (R := ℝ)).mpr hmul
  simpa only [Int.cast_mul] using hR

noncomputable def evalFactoredExpSumInt (fTerms : List (Frac × Int)) (t : ℝ) : ℝ :=
  (fTerms.map fun p => (p.2 : ℝ) * Real.exp (-Real.pi * fracVal p.1 * t)).sum

def accumSubintervalTermsInt (P D : ℕ) (itc idelta : IVal) :
    List (Frac × Int) → List IVal → Int → Option (List IVal × Int)
  | [], polyAcc, remAcc => some (polyAcc, remAcc)
  | (diff, A) :: rest, polyAcc, remAcc =>
      if decide (diff.2 ≤ 0) || decide (diff.1 < 0) then
        none
      else if diff.1 == 0 then
        match polyAcc with
        | [] => none
        | p0 :: ps =>
            accumSubintervalTermsInt P D itc idelta rest (iAdd p0 (iFromInt P A) :: ps) remAcc
      else
        let ibeta := iOfFrac P diff
        let ilam := iMulNonneg P (iPi P) ibeta
        let ix := iMulNonneg P ilam itc
        match iExpNeg P ix 11 16 with
        | none => none
        | some iexp =>
            let ilh := iMulNonneg P ilam idelta
            if ilh.hi ≤ scaleInt P then
              let tPoly := termPolyIValAux P A ilam iexp D 0 (iOne P)
              let polyAcc' := List.zipWith iAdd polyAcc tPoly
              let ilhPow := iPowNonneg P ilh D
              let eRem := (iMulNonneg P iexp ilhPow).hi
              let remJ := divCeil ((A.natAbs : Int) * eRem * ((D + 1 : ℕ) : Int))
                            ((D.factorial * D : ℕ) : Int)
              accumSubintervalTermsInt P D itc idelta rest polyAcc' (remAcc + remJ)
            else
              none

theorem accumSubintervalTermsInt_sound {P D : ℕ} (hD : 0 < D)
    {itc idelta : IVal} {tc δ h : ℝ}
    (hitc0 : 0 ≤ itc.lo) (hid0 : 0 ≤ idelta.lo)
    (htc : 0 ≤ tc) (hδ : 0 ≤ δ)
    (hitc : itc.Contains P tc) (hid : idelta.Contains P δ) (hh : |h| ≤ δ) :
    ∀ (fTerms : List (Frac × Int)) (polyAcc : List IVal) (csAcc : List ℝ)
      (remAcc : Int) (polyOut : List IVal) (remOut : Int),
      csAcc.length = D →
      List.Forall₂ (IVal.Contains P) polyAcc csAcc →
      accumSubintervalTermsInt P D itc idelta fTerms polyAcc remAcc = some (polyOut, remOut) →
      ∃ csOut : List ℝ,
        csOut.length = D ∧
        List.Forall₂ (IVal.Contains P) polyOut csOut ∧
        (2 : ℝ) ^ P * |evalFactoredExpSumInt fTerms (tc + h) -
            (evalPolyFrom csOut 0 h - evalPolyFrom csAcc 0 h)| ≤
          ((remOut - remAcc : Int) : ℝ)
  | [], polyAcc, csAcc, remAcc, polyOut, remOut, hlen, hfor, heq => by
      simp only [accumSubintervalTermsInt, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨csAcc, hlen, hfor, ?_⟩
      simp [evalFactoredExpSumInt]
  | (diff, A) :: rest, polyAcc, csAcc, remAcc, polyOut, remOut, hlen, hfor, heq => by
      unfold accumSubintervalTermsInt at heq
      by_cases hbad : (decide (diff.2 ≤ 0) || decide (diff.1 < 0)) = true
      · simp [hbad] at heq
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at heq
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hbad
        rcases hbad with ⟨hden_pos, hnum_nn⟩
        by_cases hdiff0 : (diff.1 == 0) = true
        · simp only [hdiff0, ↓reduceIte] at heq
          have hnum0 : diff.1 = 0 := by simpa using hdiff0
          have hfv0 : fracVal diff = 0 := by unfold fracVal; rw [hnum0]; simp
          cases polyAcc with
          | nil => simp at heq
          | cons p0 ps =>
              cases hfor with
              | cons hp0 hfor_ps =>
                  rename_i c0 cs
                  have hlen' : ((c0 + (A : ℝ)) :: cs).length = D := by simpa using hlen
                  have hfor' : List.Forall₂ (IVal.Contains P)
                      (iAdd p0 (iFromInt P A) :: ps) ((c0 + (A : ℝ)) :: cs) :=
                    List.Forall₂.cons (contains_iAdd hp0 (contains_iFromInt P A)) hfor_ps
                  obtain ⟨csOut, hlenOut, hforOut, hremOut⟩ :=
                    accumSubintervalTermsInt_sound hD hitc0 hid0 htc hδ hitc hid hh
                      rest _ _ remAcc polyOut remOut hlen' hfor' heq
                  refine ⟨csOut, hlenOut, hforOut, ?_⟩
                  have hhead : evalFactoredExpSumInt ((diff, A) :: rest) (tc + h) =
                      (A : ℝ) + evalFactoredExpSumInt rest (tc + h) := by
                    simp [evalFactoredExpSumInt, hfv0]
                  have hpoly : evalPolyFrom ((c0 + (A : ℝ)) :: cs) 0 h =
                      (A : ℝ) + evalPolyFrom (c0 :: cs) 0 h := by
                    simp [evalPolyFrom]; ring
                  have heq_diff : evalFactoredExpSumInt ((diff, A) :: rest) (tc + h) -
                        (evalPolyFrom csOut 0 h - evalPolyFrom (c0 :: cs) 0 h) =
                      evalFactoredExpSumInt rest (tc + h) -
                        (evalPolyFrom csOut 0 h - evalPolyFrom ((c0 + (A : ℝ)) :: cs) 0 h) := by
                    rw [hhead, hpoly]; ring
                  rwa [heq_diff]
        · simp only [hdiff0, Bool.false_eq_true, ↓reduceIte] at heq
          have hfv_nn : 0 ≤ fracVal diff :=
            div_nonneg (by exact_mod_cast hnum_nn) (by exact_mod_cast hden_pos.le)
          let ibeta := iOfFrac P diff
          let ilam := iMulNonneg P (iPi P) ibeta
          let ix := iMulNonneg P ilam itc
          have hibeta0 : 0 ≤ ibeta.lo := iOfFrac_lo_nonneg P hnum_nn hden_pos
          have hilam0 : 0 ≤ ilam.lo := iMulNonneg_lo_nonneg P (iPi_lo_nonneg P) hibeta0
          have hix0 : 0 ≤ ix.lo := iMulNonneg_lo_nonneg P hilam0 hitc0
          let lam : ℝ := Real.pi * fracVal diff
          have hlam_nn : 0 ≤ lam := mul_nonneg Real.pi_pos.le hfv_nn
          have hilam : ilam.Contains P lam :=
            contains_iMulNonneg (iPi_lo_nonneg P) hibeta0 Real.pi_pos.le
              hfv_nn (contains_iPi P) (contains_iOfFrac P diff hden_pos)
          have hix : ix.Contains P (lam * tc) :=
            contains_iMulNonneg hilam0 hitc0 hlam_nn htc hilam hitc
          cases hexp_eq : iExpNeg P ix 11 16 with
          | none =>
              have hexp_eq' : iExpNeg P (iMulNonneg P (iMulNonneg P (iPi P) (iOfFrac P diff)) itc) 11 16 = none := hexp_eq
              simp [hexp_eq'] at heq
          | some iexp =>
              have hexp_eq' : iExpNeg P (iMulNonneg P (iMulNonneg P (iPi P) (iOfFrac P diff)) itc) 11 16 = some iexp := hexp_eq
              simp only [hexp_eq'] at heq
              by_cases hilh_le : (iMulNonneg P (iMulNonneg P (iPi P) (iOfFrac P diff)) idelta).hi ≤ scaleInt P
              · simp only [hilh_le, ↓reduceIte] at heq
                obtain ⟨hiexp0, hiexp⟩ := iExpNeg_sound hix0 (mul_nonneg hlam_nn htc) hix hexp_eq
                let ilh := iMulNonneg P ilam idelta
                have hilh0 : 0 ≤ ilh.lo := iMulNonneg_lo_nonneg P hilam0 hid0
                have hilh : ilh.Contains P (lam * δ) :=
                  contains_iMulNonneg hilam0 hid0 hlam_nn hδ hilam hid
                have hlam_del_le1 : lam * δ ≤ 1 := by
                  have hSP : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
                  have h1 : (2 : ℝ) ^ P * (lam * δ) ≤ ((scaleInt P : Int) : ℝ) :=
                    le_trans hilh.2 (by exact_mod_cast hilh_le)
                  rw [scaleInt_cast] at h1
                  nlinarith
                have habs_lh : |-lam * h| ≤ 1 := by
                  rw [abs_mul, abs_neg, abs_of_nonneg hlam_nn]
                  exact le_trans (mul_le_mul_of_nonneg_left hh hlam_nn) hlam_del_le1
                let expVal : ℝ := Real.exp (-(lam * tc))
                have hexpVal_nn : 0 ≤ expVal := (Real.exp_pos _).le
                let tReal := termPolyRealAux A lam expVal D 0
                let tPoly := termPolyIValAux P A ilam iexp D 0 (iOne P)
                have htReal_len : tReal.length = D := termPolyRealAux_length A lam expVal D 0
                have htFor : List.Forall₂ (IVal.Contains P) tPoly tReal :=
                  forall2_termPolyIValAux P A hilam0 hiexp0 hlam_nn hexpVal_nn hilam hiexp
                    D 0 (scaleInt_pos P).le (by simpa using contains_iOne P)
                let csAcc' := List.zipWith (· + ·) csAcc tReal
                have hlen' : csAcc'.length = D := by
                  simp [csAcc', List.length_zipWith, hlen, htReal_len]
                have hfor' : List.Forall₂ (IVal.Contains P) (List.zipWith iAdd polyAcc tPoly) csAcc' :=
                  forall2_zipWith_iAdd hfor htFor
                let remJ : Int := divCeil ((A.natAbs : Int) * (iMulNonneg P iexp (iPowNonneg P ilh D)).hi * ((D + 1 : ℕ) : Int))
                                    ((D.factorial * D : ℕ) : Int)
                obtain ⟨csOut, hlenOut, hforOut, hremOut⟩ :=
                  accumSubintervalTermsInt_sound hD hitc0 hid0 htc hδ hitc hid hh
                    rest (List.zipWith iAdd polyAcc tPoly) csAcc' (remAcc + remJ) polyOut remOut hlen' hfor' heq
                refine ⟨csOut, hlenOut, hforOut, ?_⟩
                have hbd := Real.exp_bound habs_lh hD
                have hlh_le : |-lam * h| ^ D ≤ (lam * δ) ^ D := by
                  rw [abs_mul, abs_neg, abs_of_nonneg hlam_nn]
                  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hh hlam_nn) D
                have hpoly_add : evalPolyFrom csAcc' 0 h = evalPolyFrom csAcc 0 h + evalPolyFrom tReal 0 h :=
                  evalPolyFrom_zipWith_add h csAcc tReal 0 (hlen.trans htReal_len.symm)
                have htReal_eval : evalPolyFrom tReal 0 h =
                    (A : ℝ) * expVal * (∑ k ∈ Finset.range D, (-lam * h) ^ k / (k.factorial : ℝ)) := by
                  rw [evalPolyFrom_termPolyRealAux, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  simp [zero_add]
                have hexp_split : (A : ℝ) * Real.exp (-Real.pi * fracVal diff * (tc + h)) =
                    (A : ℝ) * expVal * Real.exp (-lam * h) := by
                  dsimp [expVal, lam]
                  rw [mul_assoc (A : ℝ), ← Real.exp_add]
                  congr 2; ring
                have hhead_err : |(A : ℝ) * Real.exp (-Real.pi * fracVal diff * (tc + h)) - evalPolyFrom tReal 0 h| ≤
                    ((A.natAbs : Int) : ℝ) * (expVal * (lam * δ) ^ D) * ((D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ))) := by
                  rw [hexp_split, htReal_eval, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hexpVal_nn]
                  have hA_abs : |(A : ℝ)| = ((A.natAbs : Int) : ℝ) := by
                    rw [← Int.cast_abs, Int.abs_eq_natAbs]
                  rw [hA_abs]
                  have hfac_nn : (0 : ℝ) ≤ (D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ)) := by positivity
                  calc ((A.natAbs : Int) : ℝ) * expVal * |Real.exp (-lam * h) - ∑ k ∈ Finset.range D, (-lam * h) ^ k / (k.factorial : ℝ)|
                      ≤ ((A.natAbs : Int) : ℝ) * expVal * (|-lam * h| ^ D * ((D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ)))) :=
                        mul_le_mul_of_nonneg_left hbd (by positivity)
                    _ ≤ ((A.natAbs : Int) : ℝ) * expVal * ((lam * δ) ^ D * ((D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ)))) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlh_le hfac_nn) (by positivity)
                    _ = ((A.natAbs : Int) : ℝ) * (expVal * (lam * δ) ^ D) * ((D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ))) := by
                        ring
                have hremJ_ge : (2 : ℝ) ^ P * (((A.natAbs : Int) : ℝ) * (expVal * (lam * δ) ^ D) *
                    ((D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ)))) ≤ (remJ : ℝ) := by
                  have hilhPow := contains_iPowNonneg P hilh0 (mul_nonneg hlam_nn hδ) hilh D
                  have heRem := contains_iMulNonneg hiexp0 (iPowNonneg_lo_nonneg P hilh0 D)
                    hexpVal_nn (pow_nonneg (mul_nonneg hlam_nn hδ) D) hiexp hilhPow
                  have hdenI : (0 : Int) < ((D.factorial * D : ℕ) : Int) := by
                    exact_mod_cast Nat.mul_pos (Nat.factorial_pos D) hD
                  have hdenR : (0 : ℝ) < ((D.factorial * D : ℕ) : ℝ) := by exact_mod_cast hdenI
                  have hceil := le_divCeil_mul ((A.natAbs : Int) * (iMulNonneg P iexp (iPowNonneg P ilh D)).hi * ((D + 1 : ℕ) : Int)) hdenI
                  have hceilR : ((A.natAbs : Int) : ℝ) * ((iMulNonneg P iexp (iPowNonneg P ilh D)).hi : ℝ) * ((D + 1 : ℕ) : ℝ) ≤
                      (remJ : ℝ) * ((D.factorial * D : ℕ) : ℝ) := by
                    have hI : (A.natAbs : Int) * (iMulNonneg P iexp (iPowNonneg P ilh D)).hi * ((D + 1 : ℕ) : Int) ≤
                        remJ * ((D.factorial * D : ℕ) : Int) := hceil
                    have hR := (Int.cast_le (R := ℝ)).mpr hI
                    simpa only [Int.cast_mul, Int.cast_natCast] using hR
                  have hrew : (2 : ℝ) ^ P * (((A.natAbs : Int) : ℝ) * (expVal * (lam * δ) ^ D) *
                      ((D.succ : ℝ) / ((D.factorial : ℝ) * (D : ℝ)))) =
                      (((A.natAbs : Int) : ℝ) * ((2 : ℝ) ^ P * (expVal * (lam * δ) ^ D)) * ((D + 1 : ℕ) : ℝ)) /
                        ((D.factorial * D : ℕ) : ℝ) := by
                    push_cast; ring
                  rw [hrew, div_le_iff₀ hdenR]
                  calc ((A.natAbs : Int) : ℝ) * ((2 : ℝ) ^ P * (expVal * (lam * δ) ^ D)) * ((D + 1 : ℕ) : ℝ)
                      ≤ ((A.natAbs : Int) : ℝ) * ((iMulNonneg P iexp (iPowNonneg P ilh D)).hi : ℝ) * ((D + 1 : ℕ) : ℝ) :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heRem.2 (by positivity)) (by positivity)
                    _ ≤ (remJ : ℝ) * ((D.factorial * D : ℕ) : ℝ) := hceilR
                have hsplit_sum : evalFactoredExpSumInt ((diff, A) :: rest) (tc + h) -
                      (evalPolyFrom csOut 0 h - evalPolyFrom csAcc 0 h) =
                    ((A : ℝ) * Real.exp (-Real.pi * fracVal diff * (tc + h)) - evalPolyFrom tReal 0 h) +
                    (evalFactoredExpSumInt rest (tc + h) - (evalPolyFrom csOut 0 h - evalPolyFrom csAcc' 0 h)) := by
                  simp only [evalFactoredExpSumInt, List.map_cons, List.sum_cons, hpoly_add]; ring
                rw [hsplit_sum]
                have htri := abs_add_le
                  ((A : ℝ) * Real.exp (-Real.pi * fracVal diff * (tc + h)) - evalPolyFrom tReal 0 h)
                  (evalFactoredExpSumInt rest (tc + h) - (evalPolyFrom csOut 0 h - evalPolyFrom csAcc' 0 h))
                have hSP_nn : (0 : ℝ) ≤ (2 : ℝ) ^ P := by positivity
                have hrem_split : ((remOut - remAcc : Int) : ℝ) =
                    (remJ : ℝ) + ((remOut - (remAcc + remJ) : Int) : ℝ) := by
                  push_cast; ring
                rw [hrem_split]
                nlinarith [mul_le_mul_of_nonneg_left htri hSP_nn,
                           mul_le_mul_of_nonneg_left hhead_err hSP_nn]
              · simp [hilh_le] at heq

def checkFactoredSubintervalInt (P D : ℕ) (fTerms : List (Frac × Int))
    (tcNum delNum den : Int) : Bool :=
  if decide (den ≤ 0) || decide (tcNum < 0) || decide (delNum < 0) || D == 0 then
    false
  else
    let itc := iOfFrac P (tcNum, den)
    let idelta := iOfFrac P (delNum, den)
    match accumSubintervalTermsInt P D itc idelta fTerms (List.replicate D iZero) 0 with
    | none => false
    | some (polyOut, remOut) =>
        match polyOut with
        | [] => false
        | p0 :: pms =>
            let finalLow := subtractHigherOrderLoss P idelta pms idelta (p0.lo - remOut)
            decide (0 ≤ finalLow)

theorem checkFactoredSubintervalInt_sound {P D : ℕ} {fTerms : List (Frac × Int)}
    {tcNum delNum den : Int}
    (hok : checkFactoredSubintervalInt P D fTerms tcNum delNum den = true)
    {t : ℝ} (ht_lo : fracVal (tcNum - delNum, den) ≤ t)
    (ht_hi : t ≤ fracVal (tcNum + delNum, den)) :
    0 ≤ evalFactoredExpSumInt fTerms t := by
  unfold checkFactoredSubintervalInt at hok
  by_cases hbad : (decide (den ≤ 0) || decide (tcNum < 0) || decide (delNum < 0) || D == 0) = true
  · simp [hbad] at hok
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_le, not_lt] at hbad
    rcases hbad with ⟨⟨⟨hden, htc_nn⟩, hδ_nn⟩, hD_ne⟩
    have hD_pos : 0 < D := Nat.pos_of_ne_zero hD_ne
    let itc := iOfFrac P (tcNum, den)
    let idelta := iOfFrac P (delNum, den)
    cases hacc : accumSubintervalTermsInt P D itc idelta fTerms (List.replicate D iZero) 0 with
    | none => simp [itc, idelta, hacc] at hok
    | some pr =>
        rcases pr with ⟨polyOut, remOut⟩
        simp only [itc, idelta, hacc] at hok
        cases polyOut with
        | nil => simp at hok
        | cons p0 pms =>
            simp only [decide_eq_true_eq] at hok
            let tcR : ℝ := fracVal (tcNum, den)
            let δR : ℝ := fracVal (delNum, den)
            have htcR_nn : 0 ≤ tcR :=
              div_nonneg (by exact_mod_cast htc_nn) (by exact_mod_cast hden.le)
            have hδR_nn : 0 ≤ δR :=
              div_nonneg (by exact_mod_cast hδ_nn) (by exact_mod_cast hden.le)
            let h : ℝ := t - tcR
            have hth : t = tcR + h := by dsimp [h]; ring
            have hh_abs : |h| ≤ δR := by
              rw [abs_le]
              have hsub : fracVal (tcNum - delNum, den) = tcR - δR := by
                dsimp [fracVal, tcR, δR]; push_cast; rw [sub_div]
              have hadd : fracVal (tcNum + delNum, den) = tcR + δR := by
                dsimp [fracVal, tcR, δR]; push_cast; rw [add_div]
              rw [hsub] at ht_lo; rw [hadd] at ht_hi
              exact ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
            obtain ⟨csOut, hlenOut, hforOut, hrem⟩ :=
              accumSubintervalTermsInt_sound hD_pos
                (iOfFrac_lo_nonneg P htc_nn hden) (iOfFrac_lo_nonneg P hδ_nn hden)
                htcR_nn hδR_nn (contains_iOfFrac P (tcNum, den) hden)
                (contains_iOfFrac P (delNum, den) hden) hh_abs
                fTerms (List.replicate D iZero) (List.replicate D 0) 0 (p0 :: pms) remOut
                List.length_replicate (forall2_replicate_iZero P D) hacc
            rw [evalPolyFrom_replicate_zero, sub_zero, sub_zero] at hrem
            cases hforOut with
            | cons hp0 hfor_pms =>
                rename_i c0 cms
                have hloss := subtractHigherOrderLoss_sound P
                  (iOfFrac_lo_nonneg P hδ_nn hden) hδR_nn
                  (contains_iOfFrac P (delNum, den) hden) hh_abs
                  pms cms 1 idelta (p0.lo - remOut) hfor_pms
                  (iOfFrac_lo_nonneg P hδ_nn hden)
                  (by simpa using contains_iOfFrac P (delNum, den) hden)
                have hpoly_split : evalPolyFrom (c0 :: cms) 0 h = c0 + evalPolyFrom cms 1 h := by
                  simp [evalPolyFrom]
                have hSP : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
                have hdiff_le : evalPolyFrom (c0 :: cms) 0 h - evalFactoredExpSumInt fTerms (tcR + h) ≤
                    |evalFactoredExpSumInt fTerms (tcR + h) - evalPolyFrom (c0 :: cms) 0 h| := by
                  rw [abs_sub_comm]; exact le_abs_self _
                have hmul : (2 : ℝ) ^ P * (evalPolyFrom (c0 :: cms) 0 h - evalFactoredExpSumInt fTerms (tcR + h)) ≤ (remOut : ℝ) :=
                  le_trans (mul_le_mul_of_nonneg_left hdiff_le hSP.le) hrem
                have h0R : (0 : ℝ) ≤ ((subtractHigherOrderLoss P idelta pms idelta (p0.lo - remOut) : Int) : ℝ) := by
                  exact_mod_cast hok
                rw [Int.cast_sub] at hloss
                rw [hth]
                have : 0 ≤ (2 : ℝ) ^ P * evalFactoredExpSumInt fTerms (tcR + h) := by
                  rw [hpoly_split] at hmul
                  linarith [hp0.1, hloss, h0R, hmul]
                exact nonneg_of_mul_nonneg_right this hSP

def checkFactoredCoverInt (P D : ℕ) (fTerms : List (Frac × Int)) :
    Frac → Frac → List (Int × Int × Int) → Bool
  | curLo, tTail, [] => fracLe tTail curLo
  | curLo, tTail, (tcNum, delNum, den) :: rest =>
      fracLe (tcNum - delNum, den) curLo &&
      checkFactoredSubintervalInt P D fTerms tcNum delNum den &&
      checkFactoredCoverInt P D fTerms (tcNum + delNum, den) tTail rest

theorem checkFactoredCoverInt_sound {P D : ℕ} {fTerms : List (Frac × Int)} :
    ∀ {curLo tTail : Frac} {cov : List (Int × Int × Int)},
      checkFactoredCoverInt P D fTerms curLo tTail cov = true →
      ∀ t : ℝ, fracVal curLo ≤ t → t < fracVal tTail → 0 ≤ evalFactoredExpSumInt fTerms t
  | curLo, tTail, [], hok, t, hlo, hlt => by
      have hR := fracLe_sound hok
      linarith
  | curLo, tTail, (tcNum, delNum, den) :: rest, hok, t, hlo, hlt => by
      simp only [checkFactoredCoverInt, Bool.and_eq_true] at hok
      rcases hok with ⟨⟨hgap, hsub⟩, hrest⟩
      by_cases ht_seg : t ≤ fracVal (tcNum + delNum, den)
      · exact checkFactoredSubintervalInt_sound hsub (le_trans (fracLe_sound hgap) hlo) ht_seg
      · push Not at ht_seg
        exact checkFactoredCoverInt_sound hrest t ht_seg.le hlt

def accumTailNegInt (P : ℕ) (itTail : IVal) : List (Frac × Int) → Int → Option Int
  | [], acc => some acc
  | (diff, A) :: rest, acc =>
      if decide (diff.2 ≤ 0) || decide (diff.1 < 0) then
        none
      else if 0 ≤ A then
        accumTailNegInt P itTail rest acc
      else
        let ilam := iMulNonneg P (iPi P) (iOfFrac P diff)
        match iExpNeg P (iMulNonneg P ilam itTail) 11 16 with
        | none => none
        | some iexp => accumTailNegInt P itTail rest (acc + A * iexp.hi)

theorem accumTailNegInt_sound {P : ℕ} {itTail : IVal} {tTail t : ℝ}
    (hit0 : 0 ≤ itTail.lo) (htTail_nn : 0 ≤ tTail)
    (hit : itTail.Contains P tTail) (ht : tTail ≤ t) :
    ∀ (rest : List (Frac × Int)) (acc out : Int),
      accumTailNegInt P itTail rest acc = some out →
      (out : ℝ) ≤ (acc : ℝ) + (2 : ℝ) ^ P * evalFactoredExpSumInt rest t
  | [], acc, out, heq => by
      simp only [accumTailNegInt, Option.some.injEq] at heq; subst heq
      simp [evalFactoredExpSumInt]
  | (diff, A) :: rest, acc, out, heq => by
      unfold accumTailNegInt at heq
      by_cases hbad : (decide (diff.2 ≤ 0) || decide (diff.1 < 0)) = true
      · simp [hbad] at heq
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at heq
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hbad
        rcases hbad with ⟨hden_pos, hnum_nn⟩
        by_cases hAnn : 0 ≤ A
        · simp only [hAnn, ↓reduceIte] at heq
          have hih := accumTailNegInt_sound hit0 htTail_nn hit ht rest acc out heq
          have hterm_nn : 0 ≤ (2 : ℝ) ^ P * ((A : ℝ) * Real.exp (-Real.pi * fracVal diff * t)) :=
            mul_nonneg (by positivity) (mul_nonneg (by exact_mod_cast hAnn) (Real.exp_pos _).le)
          have hcons : evalFactoredExpSumInt ((diff, A) :: rest) t =
              (A : ℝ) * Real.exp (-Real.pi * fracVal diff * t) + evalFactoredExpSumInt rest t := by
            simp [evalFactoredExpSumInt]
          rw [hcons, mul_add]
          linarith
        · simp only [hAnn, ↓reduceIte] at heq
          push Not at hAnn
          have hfv_nn : 0 ≤ fracVal diff :=
            div_nonneg (by exact_mod_cast hnum_nn) (by exact_mod_cast hden_pos.le)
          let ilam := iMulNonneg P (iPi P) (iOfFrac P diff)
          have hilam0 : 0 ≤ ilam.lo :=
            iMulNonneg_lo_nonneg P (iPi_lo_nonneg P) (iOfFrac_lo_nonneg P hnum_nn hden_pos)
          have hilam : ilam.Contains P (Real.pi * fracVal diff) :=
            contains_iMulNonneg (iPi_lo_nonneg P) (iOfFrac_lo_nonneg P hnum_nn hden_pos)
              Real.pi_pos.le hfv_nn (contains_iPi P) (contains_iOfFrac P diff hden_pos)
          have hlam_nn : 0 ≤ Real.pi * fracVal diff :=
            mul_nonneg Real.pi_pos.le hfv_nn
          cases hexp_eq : iExpNeg P (iMulNonneg P ilam itTail) 11 16 with
          | none =>
              have hexp_eq' : iExpNeg P (iMulNonneg P (iMulNonneg P (iPi P) (iOfFrac P diff)) itTail) 11 16 = none := hexp_eq
              simp [hexp_eq'] at heq
          | some iexp =>
              have hexp_eq' : iExpNeg P (iMulNonneg P (iMulNonneg P (iPi P) (iOfFrac P diff)) itTail) 11 16 = some iexp := hexp_eq
              simp only [hexp_eq'] at heq
              obtain ⟨_, hiexp⟩ := iExpNeg_sound
                (iMulNonneg_lo_nonneg P hilam0 hit0) (mul_nonneg hlam_nn htTail_nn)
                (contains_iMulNonneg hilam0 hit0 hlam_nn htTail_nn hilam hit) hexp_eq
              have hih := accumTailNegInt_sound hit0 htTail_nn hit ht rest (acc + A * iexp.hi) out heq
              have hexp_mono : Real.exp (-Real.pi * fracVal diff * t) ≤
                  Real.exp (-(Real.pi * fracVal diff * tTail)) := by
                apply Real.exp_le_exp.mpr
                nlinarith
              have hSP_nn : (0 : ℝ) ≤ (2 : ℝ) ^ P := by positivity
              have hexp_hi : (2 : ℝ) ^ P * Real.exp (-Real.pi * fracVal diff * t) ≤ (iexp.hi : ℝ) :=
                le_trans (mul_le_mul_of_nonneg_left hexp_mono hSP_nn) hiexp.2
              have hAR_neg : (A : ℝ) ≤ 0 := by exact_mod_cast hAnn.le
              have hterm_ge : (A : ℝ) * (iexp.hi : ℝ) ≤
                  (2 : ℝ) ^ P * ((A : ℝ) * Real.exp (-Real.pi * fracVal diff * t)) := by
                have := mul_le_mul_of_nonpos_left hexp_hi hAR_neg
                linarith
              rw [Int.cast_add, Int.cast_mul] at hih
              have hcons : evalFactoredExpSumInt ((diff, A) :: rest) t =
                  (A : ℝ) * Real.exp (-Real.pi * fracVal diff * t) + evalFactoredExpSumInt rest t := by
                simp [evalFactoredExpSumInt]
              rw [hcons, mul_add]
              linarith

def checkFactoredTailInt (P : ℕ) (fTerms : List (Frac × Int)) (tTail : Frac) : Bool :=
  if decide (tTail.2 ≤ 0) || decide (tTail.1 < 0) then
    false
  else
    match fTerms with
    | [] => true
    | (d0, A0) :: rest =>
        if d0.1 != 0 || decide (d0.2 ≤ 0) || decide (A0 ≤ 0) then
          false
        else
          match accumTailNegInt P (iOfFrac P tTail) rest (A0 * scaleInt P) with
          | none => false
          | some out => decide (0 ≤ out)

theorem checkFactoredTailInt_sound {P : ℕ} {fTerms : List (Frac × Int)} {tTail : Frac}
    (hok : checkFactoredTailInt P fTerms tTail = true)
    {t : ℝ} (ht : fracVal tTail ≤ t) :
    0 ≤ evalFactoredExpSumInt fTerms t := by
  unfold checkFactoredTailInt at hok
  by_cases htbad : (decide (tTail.2 ≤ 0) || decide (tTail.1 < 0)) = true
  · simp [htbad] at hok
  · simp only [htbad, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at htbad
    rcases htbad with ⟨htden, htnum⟩
    have htTail_nn : 0 ≤ fracVal tTail :=
      div_nonneg (by exact_mod_cast htnum) (by exact_mod_cast htden.le)
    cases fTerms with
    | nil => simp [evalFactoredExpSumInt]
    | cons hd rest =>
        rcases hd with ⟨d0, A0⟩
        dsimp only at hok
        by_cases hbad : (d0.1 != 0 || decide (d0.2 ≤ 0) || decide (A0 ≤ 0)) = true
        · simp [hbad] at hok
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok
          simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff, not_le] at hbad
          rcases hbad with ⟨⟨hd0_zero, hd0_den⟩, hA0_pos⟩
          have hd0_fv : fracVal d0 = 0 := by unfold fracVal; rw [hd0_zero]; simp
          cases hacc : accumTailNegInt P (iOfFrac P tTail) rest (A0 * scaleInt P) with
          | none => simp [hacc] at hok
          | some out =>
              simp only [hacc, decide_eq_true_eq] at hok
              have htail := accumTailNegInt_sound (iOfFrac_lo_nonneg P htnum htden)
                htTail_nn (contains_iOfFrac P tTail htden) ht
                rest (A0 * scaleInt P) out hacc
              have hout_nn : (0 : ℝ) ≤ (out : ℝ) := by exact_mod_cast hok
              rw [Int.cast_mul, scaleInt_cast] at htail
              have hhead : evalFactoredExpSumInt ((d0, A0) :: rest) t =
                  (A0 : ℝ) + evalFactoredExpSumInt rest t := by
                simp [evalFactoredExpSumInt, hd0_fv]
              rw [hhead]
              have hSP : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
              have : 0 ≤ (2 : ℝ) ^ P * ((A0 : ℝ) + evalFactoredExpSumInt rest t) := by
                linarith
              exact nonneg_of_mul_nonneg_right this hSP

def verifyFactoredHalfLineInt (P D : ℕ) (fTerms : List (Frac × Int))
    (t0 tTail : Frac) (cov : List (Int × Int × Int)) : Bool :=
  checkFactoredCoverInt P D fTerms t0 tTail cov &&
  checkFactoredTailInt P fTerms tTail

theorem verifyFactoredHalfLineInt_sound {P D : ℕ} {fTerms : List (Frac × Int)}
    {t0 tTail : Frac} {cov : List (Int × Int × Int)}
    (hok : verifyFactoredHalfLineInt P D fTerms t0 tTail cov = true) :
    ∀ t : ℝ, fracVal t0 ≤ t → 0 ≤ evalFactoredExpSumInt fTerms t := by
  simp only [verifyFactoredHalfLineInt, Bool.and_eq_true] at hok
  intro t ht
  by_cases hlt : t < fracVal tTail
  · exact checkFactoredCoverInt_sound hok.1 t ht hlt
  · push Not at hlt
    exact checkFactoredTailInt_sound hok.2 hlt

end HermiteSVP.CohnElkies.Enclosure
