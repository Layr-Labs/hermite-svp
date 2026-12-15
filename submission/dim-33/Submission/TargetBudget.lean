import Submission.TargetIterationBounds
import Submission.TargetSchurBounds

/-! Weighted base2^32 arithmetic budget for cutoff64.
The native capacity/count premises are proved. The new controller must still
bind its actual instruction costs, including all linear overhead, to this
operation model; the core bound alone is not a RISC-V certificate. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace HermiteSVP.Lll.TargetBudget
open LLLBounds

/-- Magnitude digits; each base2^32 digit occupies one64-bit memory slot. -/
def digits (bits : Nat) : Nat := (bits+31)/32
def determinantDigits (j : Nat) : Nat := digits (70*j+1)
def coefficientDigits (j : Nat) : Nat := digits (70*(j+1)+3)
def sigmaDigits (p : Nat) : Nat := digits (70*TargetSchurBounds.sigmaExponent p+p+1)
def quotientDigits : Nat := digits 2307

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

def phasePairs (k : Nat) : Nat :=
  ∑ j ∈ Finset.range k, (quotientDigits*(128+
    (∑ l ∈ Finset.range j, coefficientDigits l)+determinantDigits (j+1)))

def lovaszPairs (k : Nat) : Nat := determinantDigits (k-1)*determinantDigits (k+1)+
  coefficientDigits (k-1)^2+determinantDigits k^2

def swapPairs (k : Nat) : Nat := determinantDigits (k-1)*determinantDigits (k+1)+
  coefficientDigits (k-1)^2+(63-k)*
    (determinantDigits (k-1)*coefficientDigits k+coefficientDigits (k-1)^2+
      determinantDigits (k+1)*coefficientDigits (k-1)+coefficientDigits (k-1)*coefficientDigits k)

def phaseDivision (k : Nat) : Nat :=
  ∑ j ∈ Finset.range k, divisionCore (quotientDigits+1) (digits (70*(j+1)+2))

def swapDivision (k : Nat) : Nat :=
  divisionCore (determinantDigits k+1) (determinantDigits k)+(63-k)*
    (divisionCore (coefficientDigits (k-1)+1) (determinantDigits k)+
      divisionCore (coefficientDigits k+1) (determinantDigits k))

def initializerPairs : Nat := 64^3+2016*(determinantDigits 1)^2+
  (∑ j ∈ Finset.range 63, ((63-j)*determinantDigits (j+1)*determinantDigits 1))+
  ∑ p ∈ Finset.range 62, ((62-p)*(63-p)/2*
    (determinantDigits (p+2)*sigmaDigits p+determinantDigits (p+2)^2))

def initializerDivision : Nat :=
  ∑ p ∈ Finset.range 62, ((62-p)*(63-p)/2*
    divisionCore (sigmaDigits (p+1)) (determinantDigits (p+1)))

theorem digit_counts : quotientDigits=73 ∧ determinantDigits 64=141 ∧
    coefficientDigits 62=138 ∧ sigmaDigits 62=4415 := by decide

theorem initializer_counts : initializerPairs=1497034192 ∧ initializerDivision=45601519444 := by decide

theorem phase_pairs_bound (k : Nat) (inside : k ≤ 63) : phasePairs k+lovaszPairs k ≤ 7708832 := by
  interval_cases k <;> decide

theorem swap_pairs_bound (k : Nat) (positive : 1 ≤ k) (inside : k ≤ 63) : swapPairs k ≤ 745529 := by
  interval_cases k <;> decide

theorem phase_division_bound (k : Nat) (inside : k ≤ 63) : phaseDivision k ≤ 10330668 := by
  interval_cases k <;> decide

theorem swap_division_bound (k : Nat) (positive : 1 ≤ k) (inside : k ≤ 63) : swapDivision k ≤ 11729856 := by
  interval_cases k <;> decide

/-- Charge14 cycles per digit-product pair plus the normalized division core.
Outer-row/reset/sign/zeroing/add/sub/copy/controller overhead is separate. -/
def coreBudget (passes swaps : Nat) : Nat :=
  14*(initializerPairs+7708832*passes+745529*swaps)+
    initializerDivision+10330668*passes+11729856*swaps

theorem core_budget {n m : Nat} {basis : Hex.Matrix Int n m} {state : NativeState n m}
    {passes swaps k : Nat} (positive : 1 ≤ n) (small : n ≤ 64) (width : m ≤ 64)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (counted : CountedReachable basis passes swaps k state) :
    coreBudget passes swaps ≤ 109586777827986 := by
  have count := TargetIterationBounds.counts positive small width bounded independent counted
  unfold coreBudget
  rw [initializer_counts.1,initializer_counts.2]
  omega

theorem core_slack : 109586777827986+171888198882670=(2:Nat)^48 := by decide

end HermiteSVP.Lll.TargetBudget
