import Submission.TargetIterationBounds
import Submission.TargetSchurBounds

/-! Weighted base2^32 arithmetic budget for cutoff1024.
The native capacity/count premises are proved. The new controller must still
bind its actual instruction costs, including all linear overhead, to this
operation model; the core bound alone is not a RISC-V certificate. -/
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace HermiteSVP.Lll.TargetBudget
open LLLBounds

/-- Magnitude digits; each base2^32 digit occupies one64-bit memory slot. -/
def digits (bits : Nat) : Nat := (bits+31)/32
def determinantDigits (j : Nat) : Nat := digits (1098*j+1)
def coefficientDigits (j : Nat) : Nat := digits (1098*(j+1)+6)
def sigmaDigits (p : Nat) : Nat := digits (1098*TargetSchurBounds.sigmaExponent p+p+1)
def quotientDigits : Nat := digits 563206

theorem bits_le_digits (bits : Nat) : bits ≤ 32*digits bits := by unfold digits; omega

theorem fits_digits {value : Int} {bits : Nat} (bound : |value| < 2^bits) :
    |value| < 2^(32*digits bits) :=
  bound.trans_le (pow_le_pow_right₀ (by norm_num) (bits_le_digits bits))

/-- A small signed floor quotient also bounds the unsigned magnitude quotient. -/
theorem unsigned_quotient_le_floor (value : Int) (denominator : Nat) (positive : 0 < denominator) :
    value.natAbs/denominator ≤ (Int.fdiv value (denominator:Int)).natAbs := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (Nat.cast_nonneg denominator)]
  have denPositive : (0:Int) < denominator := by exact_mod_cast positive
  have remPositive := Int.emod_nonneg value (ne_of_gt denPositive)
  have remSmall := Int.emod_lt_of_pos value denPositive
  have decomposition := Int.ediv_mul_add_emod value (denominator:Int)
  have triangle := abs_add_le (value/(denominator:Int)*(denominator:Int)) (value%(denominator:Int))
  rw [decomposition,abs_mul,abs_of_pos denPositive,abs_of_nonneg remPositive] at triangle
  have integerBound : |value| < (denominator:Int)*(|value/(denominator:Int)|+1) := by nlinarith
  have naturalBound : value.natAbs < denominator*((value/(denominator:Int)).natAbs+1) := by
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at integerBound
    exact_mod_cast integerBound
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul positive).mpr (by simpa [Nat.mul_comm] using naturalBound))

/-- A q-digit quotient bounds the number of normalized long-division windows
by q+1, even if the divisor has fewer digits than its allocated capacity. -/
theorem quotient_windows (radix numerator denominator n m q : Nat) (radixLarge : 1 < radix)
    (denPositive : 0 < denominator) (divisorWidth : denominator < radix^m)
    (numeratorWidth : 0 < n → radix^(n-1) ≤ numerator)
    (quotientWidth : numerator/denominator < radix^q) : n-m+1 ≤ q+1 := by
  by_cases empty : n=0
  · omega
  have successor : numerator/denominator+1 ≤ radix^q := by omega
  have numeratorBound : numerator < radix^(m+q) := by
    calc
      _ < denominator*(numerator/denominator+1) := Nat.lt_mul_div_succ numerator denPositive
      _ ≤ denominator*radix^q := Nat.mul_le_mul_left denominator successor
      _ < radix^m*radix^q := Nat.mul_lt_mul_of_pos_right divisorWidth (by positivity)
      _ = _ := (Nat.pow_add radix m q).symm
  have exponent := (Nat.pow_lt_pow_iff_right radixLarge).mp
    ((numeratorWidth (by omega)).trans_lt numeratorBound)
  omega

/-- The normalized division core bound supplied by its counted machine loop. -/
def divisionCore (windows denominator : Nat) : Nat := 16+windows*(30*denominator+100)

theorem divisionCore_mono {windows denominator windowsCap denominatorCap : Nat}
    (hw : windows ≤ windowsCap) (hd : denominator ≤ denominatorCap) :
    divisionCore windows denominator ≤ divisionCore windowsCap denominatorCap := by
  unfold divisionCore
  nlinarith

end HermiteSVP.Lll.TargetBudget
