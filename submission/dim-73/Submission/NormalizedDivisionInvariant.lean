import Mathlib.Tactic

/-! Mathematical refinement of high-to-low long division.  A machine window
implementation supplies one exact divmod; these lemmas assemble the windows
into the quotient and remainder of the original numerator. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace HermiteSVP.Lll.NormalizedDivisionInvariant

/-- At `remaining` unprocessed digits, the processed quotient and residual
still reconstruct the original numerator. -/
structure Invariant (radix divisor original remaining quotient residual : Nat) : Prop where
  reconstruct : original = quotient*divisor+residual
  residual_lt : residual < divisor*radix^remaining

theorem low_high (radix residual j : Nat) :
    residual = residual%radix^j+(residual/radix^j)*radix^j := by
  have split := Nat.div_add_mod residual (radix^j)
  simpa only [Nat.mul_comm,Nat.add_comm] using split.symm

theorem window_lt (radix divisor residual j : Nat) (radixPositive : 0 < radix)
    (bound : residual < divisor*radix^(j+1)) :
    residual/radix^j < divisor*radix := by
  apply (Nat.div_lt_iff_lt_mul (pow_pos radixPositive j)).mpr
  simpa only [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound

/-- A divisor fitting in `m` digits requires exactly its following `m+1`
digits from the residual; every still-higher digit is zero. -/
theorem window_fits (radix divisor residual j m : Nat) (radixPositive : 0 < radix)
    (bound : residual < divisor*radix^(j+1)) (divisorFits : divisor < radix^m) :
    residual/radix^j < radix^(m+1) := by
  calc
    residual/radix^j < divisor*radix := window_lt radix divisor residual j radixPositive bound
    _ < radix^m*radix := Nat.mul_lt_mul_of_pos_right divisorFits radixPositive
    _ = radix^(m+1) := (pow_succ _ _).symm

theorem window_truncate (radix divisor residual j m : Nat) (radixPositive : 0 < radix)
    (bound : residual < divisor*radix^(j+1)) (divisorFits : divisor < radix^m) :
    (residual/radix^j)%radix^(m+1) = residual/radix^j :=
  Nat.mod_eq_of_lt (window_fits radix divisor residual j m radixPositive bound divisorFits)

/-- Replacing the high window leaves the low `j` digits intact. -/
theorem replace_window (radix residual j remainder : Nat) (radixPositive : 0 < radix) :
    (residual%radix^j+remainder*radix^j)%radix^j = residual%radix^j ∧
    (residual%radix^j+remainder*radix^j)/radix^j = remainder := by
  have low := Nat.mod_lt residual (pow_pos radixPositive j)
  constructor
  · simp
  · rw [Nat.add_mul_div_right _ _ (pow_pos radixPositive j),Nat.div_eq_of_lt low]
    omega

/-- A fresh quotient digit can be written into the zero low portion of the
partially assembled quotient. -/
theorem quotient_digit (radix quotient q j : Nat) (radixPositive : 0 < radix)
    (aligned : radix^(j+1) ∣ quotient) (digit : q < radix) :
    radix^j ∣ quotient+q*radix^j ∧
    ((quotient+q*radix^j)/radix^j)%radix = q := by
  rcases aligned with ⟨high,equal⟩
  have assemble : quotient+q*radix^j = radix^j*(radix*high+q) := by
    rw [equal,pow_succ]
    ring
  rw [assemble]
  constructor
  · exact dvd_mul_right _ _
  · rw [Nat.mul_div_cancel_left _ (pow_pos radixPositive j)]
    simp [Nat.mod_eq_of_lt digit]

/-- The residual replacement is the subtraction performed by a window
multiply-subtract/add-back implementation. -/
theorem residual_subtraction (radix divisor residual q r j : Nat)
    (windowEquation : residual/radix^j = q*divisor+r) :
    residual%radix^j+r*radix^j = residual-(q*divisor)*radix^j := by
  have split := low_high radix residual j
  rw [windowEquation] at split
  have formed : (residual%radix^j+r*radix^j)+(q*divisor)*radix^j = residual := by
    nlinarith
  calc
    residual%radix^j+r*radix^j =
        ((residual%radix^j+r*radix^j)+(q*divisor)*radix^j)-(q*divisor)*radix^j :=
      (Nat.add_sub_cancel _ _).symm
    _ = residual-(q*divisor)*radix^j := congrArg (fun x => x-(q*divisor)*radix^j) formed

/-- The central machine-facing rule: any exact divmod of the current high
window emits one radix digit and establishes the next outer invariant. -/
theorem step_of_divmod (radix divisor original j quotient residual q r : Nat)
    (radixPositive : 0 < radix) (_divisorPositive : 0 < divisor)
    (current : Invariant radix divisor original (j+1) quotient residual)
    (windowEquation : residual/radix^j = q*divisor+r) (remainderSmall : r < divisor) :
    q < radix ∧
    Invariant radix divisor original j
      (quotient+q*radix^j) (residual%radix^j+r*radix^j) := by
  have windowSmall := window_lt radix divisor residual j radixPositive current.residual_lt
  have digit : q < radix := by
    by_contra large
    have product := Nat.mul_le_mul_right divisor (Nat.le_of_not_gt large)
    nlinarith
  have split := low_high radix residual j
  have lowSmall := Nat.mod_lt residual (pow_pos radixPositive j)
  refine ⟨digit,⟨?_,?_⟩⟩
  · calc
      original = quotient*divisor+residual := current.reconstruct
      _ = quotient*divisor+(residual%radix^j+(q*divisor+r)*radix^j) := by
        rw [← windowEquation,← split]
      _ = _ := by ring
  · have scaled := Nat.mul_le_mul_right (radix^j) (show r+1 ≤ divisor by omega)
    nlinarith

def step (radix divisor j : Nat) (state : Nat×Nat) : Nat×Nat :=
  let window := state.2/radix^j
  (state.1+(window/divisor)*radix^j,
    state.2%radix^j+(window%divisor)*radix^j)

theorem step_invariant (radix divisor original j : Nat) (state : Nat×Nat)
    (radixPositive : 0 < radix) (divisorPositive : 0 < divisor)
    (current : Invariant radix divisor original (j+1) state.1 state.2) :
    Invariant radix divisor original j (step radix divisor j state).1
      (step radix divisor j state).2 := by
  apply (step_of_divmod radix divisor original j state.1 state.2
    ((state.2/radix^j)/divisor) ((state.2/radix^j)%divisor)
    radixPositive divisorPositive current ?_ (Nat.mod_lt _ divisorPositive)).2
  simpa only [Nat.mul_comm] using (Nat.div_add_mod (state.2/radix^j) divisor).symm

/-- Complete the remaining windows, from the highest digit down to digit zero. -/
def run (radix divisor : Nat) : Nat → (Nat×Nat) → (Nat×Nat)
  | 0,state => state
  | j+1,state => run radix divisor j (step radix divisor j state)

theorem run_invariant (radix divisor original remaining : Nat) (state : Nat×Nat)
    (radixPositive : 0 < radix) (divisorPositive : 0 < divisor)
    (current : Invariant radix divisor original remaining state.1 state.2) :
    Invariant radix divisor original 0 (run radix divisor remaining state).1
      (run radix divisor remaining state).2 := by
  induction remaining generalizing state with
  | zero => exact current
  | succ j ih =>
    exact ih (step radix divisor j state)
      (step_invariant radix divisor original j state radixPositive divisorPositive current)

theorem invariant_zero (radix divisor original quotient residual : Nat)
    (divisorPositive : 0 < divisor)
    (finished : Invariant radix divisor original 0 quotient residual) :
    quotient = original/divisor ∧ residual = original%divisor := by
  have small : residual < divisor := by simpa using finished.residual_lt
  rw [finished.reconstruct]
  constructor
  · rw [Nat.mul_comm quotient divisor,Nat.mul_add_div divisorPositive,
      Nat.div_eq_of_lt small,Nat.add_zero]
  · simp [Nat.mod_eq_of_lt small]

theorem run_exact (radix divisor original remaining : Nat) (state : Nat×Nat)
    (radixPositive : 0 < radix) (divisorPositive : 0 < divisor)
    (current : Invariant radix divisor original remaining state.1 state.2) :
    (run radix divisor remaining state).1 = original/divisor ∧
    (run radix divisor remaining state).2 = original%divisor :=
  invariant_zero radix divisor original _ _ divisorPositive
    (run_invariant radix divisor original remaining state radixPositive divisorPositive current)

theorem run_initial (radix divisor original remaining : Nat)
    (radixPositive : 0 < radix) (divisorPositive : 0 < divisor)
    (bound : original < divisor*radix^remaining) :
    run radix divisor remaining (0,original) = (original/divisor,original%divisor) := by
  have result := run_exact radix divisor original remaining (0,original)
    radixPositive divisorPositive ⟨by simp,bound⟩
  exact Prod.ext result.1 result.2

/-- Ordinary significant-width bounds provide the initial outer invariant. -/
theorem initial_bound (radix numerator divisor n m : Nat) (_radixPositive : 0 < radix)
    (positiveWidth : 0 < m) (widths : m ≤ n)
    (numeratorWidth : numerator < radix^n) (divisorWidth : radix^(m-1) ≤ divisor) :
    numerator < divisor*radix^(n-m+1) := by
  have exponents : m-1+(n-m+1)=n := by omega
  calc
    numerator < radix^n := numeratorWidth
    _ = radix^(m-1)*radix^(n-m+1) := by rw [← pow_add,exponents]
    _ ≤ divisor*radix^(n-m+1) := Nat.mul_le_mul_right _ divisorWidth

/-- The cost model follows the same descending order as `run`. -/
def price (cost : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => cost j+price cost j

theorem price_eq_sum (cost : Nat → Nat) (remaining : Nat) :
    price cost remaining = ∑ j ∈ Finset.range remaining, cost j := by
  induction remaining with
  | zero => simp [price]
  | succ j ih => rw [price,Finset.sum_range_succ,ih,Nat.add_comm]

theorem price_bound (cost : Nat → Nat) (remaining cap : Nat)
    (bounded : ∀ j < remaining, cost j ≤ cap) : price cost remaining ≤ remaining*cap := by
  induction remaining with
  | zero => simp [price]
  | succ j ih =>
    have previous := ih (fun i hi => bounded i (by omega))
    have current := bounded j (by omega)
    rw [price,Nat.succ_mul]
    omega

theorem normalized_core_bound (cost : Nat → Nat) (remaining divisorDigits : Nat)
    (bounded : ∀ j < remaining, cost j ≤ 30*divisorDigits+100) :
    16+price cost remaining ≤ 16+remaining*(30*divisorDigits+100) := by
  have result := price_bound cost remaining (30*divisorDigits+100) bounded
  omega

end HermiteSVP.Lll.NormalizedDivisionInvariant
