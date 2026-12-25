import Submission.Digit32Capacity
import Submission.Digit32AddSub

namespace HermiteSVP.Lll.Digit32FloorMath
open RiscvZkvm.Rv64 Digit32
set_option maxHeartbeats 1000000

def magnitude (negative : Bool) (a d : Nat) : Nat :=
  a/d + if negative=true ∧ a%d≠0 then 1 else 0

def signedNat (negative : Bool) (a : Nat) : Int := if negative then -(a : Int) else (a : Int)

theorem floor_exact (negative : Bool) (a d : Nat) (positive : 0<d) :
    signedNat negative (magnitude negative a d)=(signedNat negative a).fdiv (d : Int) := by
  have nonzero : d≠0 := by omega
  have nonnegative : (0 : Int)≤d := by omega
  cases negative with
  | false =>
    simp only [magnitude,Bool.false_eq_true,false_and,ite_false,Nat.add_zero,signedNat]
    rw [Int.fdiv_eq_ediv_of_nonneg _ nonnegative]
    simp
  | true =>
    simp only [signedNat,Bool.true_eq,ite_true]
    rw [Int.neg_fdiv,Int.fdiv_eq_ediv_of_nonneg _ nonnegative]
    by_cases exact : a%d=0
    · simp [magnitude,exact,nonzero,Int.natCast_dvd_natCast,Nat.dvd_iff_mod_eq_zero]
    · simp [magnitude,exact,nonzero,Int.natCast_dvd_natCast,Nat.dvd_iff_mod_eq_zero] <;> ring

theorem magnitude_le (negative : Bool) (a d : Nat) (positive : 0<d) :
    magnitude negative a d≤a := by
  unfold magnitude
  split
  · rename_i correction
    have remPositive : 0<a%d := by omega
    have equation := Nat.mod_add_div a d
    have scale : a/d≤d*(a/d) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (a/d) (show 1≤d by omega)
    omega
  · simpa only [Nat.add_zero] using Nat.div_le_self a d

theorem magnitude_small (negative : Bool) (a d : Nat) (small : a<d) :
    magnitude negative a d=if negative=true ∧ a≠0 then 1 else 0 := by
  simp only [magnitude,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,Nat.zero_add]

theorem magnitude_equal (negative : Bool) (d : Nat) (positive : 0<d) :
    magnitude negative d d=1 := by
  simp [magnitude,Nat.div_self positive]

theorem magnitude_zero (negative : Bool) (d : Nat) : magnitude negative 0 d=0 := by
  simp [magnitude]

/-- Scaling both operands preserves the quotient and preserves whether division is exact. -/
theorem normalized_magnitude (negative : Bool) (a d shift : Nat) :
    magnitude negative (a*2^shift) (d*2^shift)=magnitude negative a d := by
  have quotient := normalization_recover a d shift
  have rem : (a*2^shift)%(d*2^shift)=a%d*2^shift := Nat.mul_mod_mul_right (2^shift) a d
  have scale : 0<2^shift := pow_pos (by decide) _
  have zero : (a*2^shift)%(d*2^shift)=0 ↔ a%d=0 := by
    rw [rem,Nat.mul_eq_zero]
    simp only [Nat.ne_of_gt scale,or_false]
  unfold magnitude
  rw [quotient.1]
  simp only [ne_eq,zero]

/-- Incrementing quotient digits has a one-bit final carry and exact radix value. -/
theorem increment_spec (ws : List Word) (carry : Word) (digits : Digits ws) (bit : carry.toNat≤1) :
    let result := addLong ws [] carry
    result.1.length=ws.length ∧ Digits result.1 ∧ result.2.toNat≤1 ∧
      value result.1+base^ws.length*result.2.toNat=value ws+carry.toNat := by
  simpa only [value,Nat.add_zero] using addLong_spec ws [] carry (by simp) digits (by simp [Digits]) bit

/-- A nonzero final increment carry can be appended within the numerator's capacity. -/
theorem append_room (low carry k n target : Nat) (nonzero : 0<carry)
    (equation : low+base^k*carry=target) (fits : target<base^n) : k<n := by
  have lower : base^k≤target := by nlinarith
  by_contra no
  have exponents : n≤k := by omega
  have monotone := Nat.pow_le_pow_right (show 1≤base by decide) exponents
  omega

theorem floor_fits (negative : Bool) (a d n : Nat) (positive : 0<d) (fits : a<base^n) :
    magnitude negative a d<base^n := lt_of_le_of_lt (magnitude_le negative a d positive) fits

/-- Canonical divisor length supplies the strict leading-window bound for the core. -/
theorem window_bound (a d n m shift : Nat) (positive : 0<m) (lengths : m≤n)
    (numerator : a<base^n) (divisor : base^(m-1)≤d) :
    a*2^shift < (d*2^shift)*base^(n-m+1) := by
  have exponents : m-1+(n-m+1)=n := by omega
  have lower := Nat.mul_le_mul_right (base^(n-m+1)) divisor
  rw [← Nat.pow_add,exponents] at lower
  have scaled := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le numerator lower)
    (pow_pos (by decide : 0<2) shift)
  simpa only [Nat.mul_assoc,Nat.mul_comm (base^(n-m+1)) (2^shift)] using scaled

end HermiteSVP.Lll.Digit32FloorMath
