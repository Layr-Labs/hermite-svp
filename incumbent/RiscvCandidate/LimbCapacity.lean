import RiscvCandidate.ShiftCanonical
import RiscvCandidate.ProgramMemory

/-! Canonical high limbs turn bounds on integer magnitude into storage bounds.
These are lower bounds on the represented value, complementing limbValue_lt_pow. -/
namespace HermiteSVP.RiscvCandidate.LimbCapacity

/-- A canonical nonempty representation uses its high limb. -/
theorem high_power_le_value (digits : List Nat)
    (nonempty : digits≠[]) (canonical : digits≠[] → digits.getLast!≠0) :
    limbBase^(digits.length-1)≤limbValue digits := by
  induction digits using List.reverseRecOn with
  | nil => exact False.elim (nonempty rfl)
  | append_singleton digits last _ =>
    have lastPositive : 0<last := by
      have h:=canonical (by simp)
      simp at h
      omega
    have product:=Nat.le_mul_of_pos_right (limbBase^digits.length) lastPositive
    simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel,limbValue_append,
      limbValue,Nat.mul_zero,Nat.add_zero]
    omega

/-- This version is convenient when the storage capacity is known in limbs. -/
theorem length_le_of_lt_capacity (digits : List Nat) (capacity : Nat)
    (canonical : digits≠[] → digits.getLast!≠0)
    (bound : limbValue digits<2^(32*capacity)) :
    digits.length≤capacity := by
  by_contra tooLong
  have nonempty : digits≠[] := by intro h;subst digits;simp at tooLong
  have length : capacity≤digits.length-1 := by omega
  have powers:=Nat.pow_le_pow_right (show 0<limbBase by decide) length
  have lower:=high_power_le_value digits nonempty canonical
  have capacityEq : limbBase^capacity=2^(32*capacity) := by rw [limbBase,pow_mul]
  rw [capacityEq] at powers
  omega

/-- A strict k-bit magnitude bound requires at most ceil(k/32) limbs. -/
theorem length_le_of_lt_pow (digits : List Nat) (bits : Nat)
    (canonical : digits≠[] → digits.getLast!≠0)
    (bound : limbValue digits<2^bits) :
    digits.length≤(bits+31)/32 := by
  apply length_le_of_lt_capacity digits ((bits+31)/32) canonical
  have round : bits≤32*((bits+31)/32) := by omega
  exact bound.trans_le (Nat.pow_le_pow_right (by decide) round)

/-- The non-strict magnitude bound permits one extra high bit, including exact
powers of two. This form directly consumes the global LLL inequalities. -/
theorem length_le_of_le_pow (digits : List Nat) (bits : Nat)
    (canonical : digits≠[] → digits.getLast!≠0)
    (bound : limbValue digits≤2^bits) :
    digits.length≤bits/32+1 := by
  apply length_le_of_lt_capacity digits (bits/32+1) canonical
  have round : bits<32*(bits/32+1) := by omega
  exact bound.trans_lt (Nat.pow_lt_pow_right (by decide) round)

theorem length_le_173 (digits : List Nat)
    (canonical : digits≠[] → digits.getLast!≠0)
    (bound : limbValue digits≤2^5506) : digits.length≤173 := by
  simpa using length_le_of_le_pow digits 5506 canonical bound

theorem length_lt_256 (digits : List Nat)
    (canonical : digits≠[] → digits.getLast!≠0)
    (bound : limbValue digits≤2^5506) : digits.length<256 := by
  have h:=length_le_173 digits canonical bound
  omega

/-- The largest size-reduction product has a 4895-bit quotient operand and a
610-bit source operand; their canonical input lengths sum to at most 173. -/
theorem multiply_input_lengths_le_173 (first second : List Nat)
    (firstCanonical : first≠[] → first.getLast!≠0)
    (secondCanonical : second≠[] → second.getLast!≠0)
    (firstBound : limbValue first≤2^4895)
    (secondBound : limbValue second≤2^610) :
    first.length+second.length≤173 := by
  have firstLength:=length_le_of_le_pow first 4895 firstCanonical firstBound
  have secondLength:=length_le_of_le_pow second 610 secondCanonical secondBound
  norm_num at firstLength secondLength
  omega

/-- Transfer from the canonical machine-memory relation to a bit bound. -/
theorem stored_length_le (state : Riscv.State) (address : BitVec 64)
    (negative : Bool) (digits : List Nat) (bits : Nat)
    (stored : ProgramMemory.Stores state address negative digits)
    (bound : (signedLimbValue negative digits).natAbs≤2^bits) :
    digits.length≤bits/32+1 := by
  apply length_le_of_le_pow digits bits stored.2.2.2.2.2.1
  simpa only [signedLimbValue_natAbs] using bound

end HermiteSVP.RiscvCandidate.LimbCapacity
