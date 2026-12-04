import Mathlib.Tactic

/-!
Unsigned restoring division for the multiword arithmetic routines.

The dividend is scanned from its most significant bit. Every iteration
doubles the remainder, inserts one bit, and performs at most one subtraction.
This avoids relying on an unverified estimate of a multiword quotient digit.
The RV implementation must refine this loop and account for its bit scans.
-/

namespace HermiteSVP.RiscvCandidate.RestoringDivision

def step (divisor : Nat) (state : Nat × Nat) (bit : Bool) : Nat × Nat :=
  let next := 2 * state.2 + bit.toNat
  if divisor ≤ next then
    (2 * state.1 + 1, next - divisor)
  else
    (2 * state.1, next)

def divideLoop (divisor : Nat) : List Bool → Nat × Nat → Nat × Nat
  | [], state => state
  | bit :: bits, state => divideLoop divisor bits (step divisor state bit)

def readLoop : List Bool → Nat → Nat
  | [], value => value
  | bit :: bits, value => readLoop bits (2 * value + bit.toNat)

def divide (divisor : Nat) (bits : List Bool) : Nat × Nat :=
  divideLoop divisor bits (0, 0)

def value (bits : List Bool) : Nat := readLoop bits 0

theorem step_spec (divisor q r : Nat) (bit : Bool) (hr : r < divisor) :
    divisor * (step divisor (q, r) bit).1 + (step divisor (q, r) bit).2 =
        2 * (divisor * q + r) + bit.toNat ∧
      (step divisor (q, r) bit).2 < divisor := by
  have hb : bit.toNat ≤ 1 := by cases bit <;> decide
  unfold step
  dsimp
  split
  next h =>
    dsimp
    have hsub := Nat.sub_add_cancel h
    constructor
    · nlinarith
    · omega
  next h =>
    dsimp
    constructor
    · ring
    · omega

theorem divideLoop_spec (divisor : Nat) (bits : List Bool) (q r : Nat)
    (hr : r < divisor) :
    divisor * (divideLoop divisor bits (q, r)).1 +
        (divideLoop divisor bits (q, r)).2 =
      readLoop bits (divisor * q + r) ∧
      (divideLoop divisor bits (q, r)).2 < divisor := by
  induction bits generalizing q r with
  | nil => exact ⟨rfl, hr⟩
  | cons bit bits ih =>
    have hs := step_spec divisor q r bit hr
    have hi := ih (step divisor (q, r) bit).1 (step divisor (q, r) bit).2 hs.2
    simp only [Prod.mk.eta] at hi
    simpa only [divideLoop, readLoop, hs.1] using hi

/-- Exact quotient and remainder for every positive divisor, including
dividends smaller than the divisor and bit strings with leading zeroes. -/
theorem divide_correct (divisor : Nat) (hd : 0 < divisor) (bits : List Bool) :
    (divide divisor bits).1 = value bits / divisor ∧
      (divide divisor bits).2 = value bits % divisor := by
  have h := divideLoop_spec divisor bits 0 0 hd
  change divisor * (divide divisor bits).1 + (divide divisor bits).2 =
    value bits ∧ (divide divisor bits).2 < divisor at h
  have hq : value bits / divisor = (divide divisor bits).1 :=
    Nat.div_eq_of_lt_le (by nlinarith [h.1]) (by nlinarith [h.1, h.2])
  have hr := Nat.div_add_mod (value bits) divisor
  rw [hq] at hr
  exact ⟨hq.symm, by omega⟩

/-- The temporary remainder requires only one extra bit beyond the
divisor's capacity. -/
theorem step_temporary_bound (bits divisor r : Nat) (bit : Bool)
    (hd : divisor ≤ 2 ^ bits) (hr : r < divisor) :
    2 * r + bit.toNat < 2 ^ (bits + 1) := by
  have hb : bit.toNat ≤ 1 := by cases bit <;> decide
  rw [pow_succ]
  omega

theorem readLoop_bound (bits : List Bool) (initial : Nat) :
    readLoop bits initial < (initial + 1) * 2 ^ bits.length := by
  induction bits generalizing initial with
  | nil => simp [readLoop]
  | cons bit bits ih =>
    have hb : bit.toNat ≤ 1 := by cases bit <;> decide
    have hi := ih (2 * initial + bit.toNat)
    simp only [readLoop, List.length_cons, pow_succ]
    calc
      readLoop bits (2 * initial + bit.toNat) <
          (2 * initial + bit.toNat + 1) * 2 ^ bits.length := hi
      _ ≤ (2 * initial + 2) * 2 ^ bits.length := by
        exact Nat.mul_le_mul_right _ (by omega)
      _ = (initial + 1) * (2 ^ bits.length * 2) := by ring

theorem quotient_fits (divisor : Nat) (hd : 0 < divisor) (bits : List Bool) :
    (divide divisor bits).1 < 2 ^ bits.length := by
  rw [(divide_correct divisor hd bits).1]
  exact (Nat.div_le_self _ _).trans_lt (by
    simpa only [value, zero_add, one_mul] using readLoop_bound bits 0)

theorem readLoop_append (left right : List Bool) (initial : Nat) :
    readLoop (left ++ right) initial = readLoop right (readLoop left initial) := by
  induction left generalizing initial with
  | nil => rfl
  | cons bit bits ih => exact ih _

theorem value_snoc (bits : List Bool) (bit : Bool) :
    value (bits ++ [bit]) = 2 * value bits + bit.toNat := by
  simp only [value, readLoop_append, readLoop]

def lowBit (a : Nat) : Bool := a % 2 == 1

theorem lowBit_toNat (a : Nat) : (lowBit a).toNat = a % 2 := by
  have hm := Nat.mod_lt a (by decide : 0 < 2)
  by_cases h : a % 2 = 1
  · simp [lowBit, h]
  · have hz : a % 2 = 0 := by omega
    simp [lowBit, hz]

/-- Fixed-capacity, most-significant-bit-first representation. -/
def bitsOf : Nat → Nat → List Bool
  | 0, _ => []
  | width + 1, a => bitsOf width (a / 2) ++ [lowBit a]

theorem bitsOf_length (width a : Nat) : (bitsOf width a).length = width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih => simp [bitsOf, ih]

theorem bitsOf_value (width a : Nat) (ha : a < 2 ^ width) :
    value (bitsOf width a) = a := by
  induction width generalizing a with
  | zero =>
    have hz : a = 0 := by simpa using ha
    subst a
    rfl
  | succ width ih =>
    have hh : a / 2 < 2 ^ width := by
      rw [pow_succ] at ha
      omega
    rw [bitsOf, value_snoc, ih _ hh, lowBit_toNat]
    exact Nat.div_add_mod a 2

theorem divide_nat_correct (width a divisor : Nat)
    (ha : a < 2 ^ width) (hd : 0 < divisor) :
    divide divisor (bitsOf width a) = (a / divisor, a % divisor) := by
  have h := divide_correct divisor hd (bitsOf width a)
  rw [bitsOf_value width a ha] at h
  exact Prod.ext h.1 h.2

def signedQuotient (negative : Bool) (q r : Nat) : Int :=
  if negative then -(q : Int) - (if r = 0 then 0 else 1) else (q : Int)

/-- Correct the sign after unsigned division. For a negative dividend
with a nonzero remainder, floor division rounds down by one. LLL uses
this convention, rather than truncation towards zero. -/
theorem signedQuotient_correct (negative : Bool) (a divisor q r : Nat)
    (hd : 0 < divisor) (hsplit : divisor * q + r = a) (hr : r < divisor) :
    signedQuotient negative q r =
      (if negative then -(a : Int) else (a : Int)) / (divisor : Int) := by
  have hdZ : (0 : Int) < divisor := by exact_mod_cast hd
  have hrZ : (r : Int) < divisor := by exact_mod_cast hr
  have hsZ : (divisor : Int) * q + r = a := by exact_mod_cast hsplit
  have hr0 : (0 : Int) ≤ r := by positivity
  symm
  rw [Int.ediv_eq_iff_of_pos hdZ]
  cases negative with
  | false =>
    simp only [Bool.false_eq_true, if_false, signedQuotient]
    constructor <;> nlinarith
  | true =>
    simp only [if_true, signedQuotient]
    by_cases hz : r = 0
    · subst r
      simp only [ite_true, sub_zero, Nat.cast_zero] at *
      constructor <;> nlinarith
    · have hrpos : (0 : Int) < r := by exact_mod_cast Nat.pos_of_ne_zero hz
      simp only [hz, if_false]
      constructor <;> nlinarith

end HermiteSVP.RiscvCandidate.RestoringDivision
