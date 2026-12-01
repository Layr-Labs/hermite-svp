import RiscvCandidate.ProgramDivHead
import RiscvCandidate.LimbCapacity

/-! Prefix invariants and limb-capacity bounds for the actual binary division
loop. The counter is the number of dividend bits still to be read. -/

namespace HermiteSVP.RiscvCandidate.ProgramDiv

open Riscv ProgramMemory

set_option maxRecDepth 10000
set_option maxHeartbeats 600000

def PrefixInvariant (numerator divisor remaining quotient remainder : Nat) : Prop :=
  divisor * quotient + remainder = numerator / 2 ^ remaining ∧ remainder < divisor

theorem testBit_toNat_mod (value bit : Nat) :
    (Nat.testBit value bit).toNat = value / 2 ^ bit % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (value / 2 ^ bit) with h | h <;>
    simp [h, Bool.toNat]

theorem prefix_next_bit (numerator bit : Nat) :
    2 * (numerator / 2 ^ (bit + 1)) + (Nat.testBit numerator bit).toNat =
      numerator / 2 ^ bit := by
  rw [testBit_toNat_mod, pow_succ, ← Nat.div_div_eq_div_mul]
  exact Nat.div_add_mod (numerator / 2 ^ bit) 2

theorem PrefixInvariant.step {numerator divisor bit quotient remainder : Nat}
    (invariant : PrefixInvariant numerator divisor (bit + 1) quotient remainder) :
    PrefixInvariant numerator divisor bit
      (RestoringDivision.step divisor (quotient, remainder) (Nat.testBit numerator bit)).1
      (RestoringDivision.step divisor (quotient, remainder) (Nat.testBit numerator bit)).2 := by
  have next := RestoringDivision.step_spec divisor quotient remainder
    (Nat.testBit numerator bit) invariant.2
  refine ⟨?_, next.2⟩
  rw [next.1, invariant.1]
  exact prefix_next_bit numerator bit

theorem PrefixInvariant.initial (numerator divisor width : Nat)
    (positive : 0 < divisor) (fits : numerator < 2 ^ width) :
    PrefixInvariant numerator divisor width 0 0 := by
  exact ⟨by simp [Nat.div_eq_of_lt fits], positive⟩

theorem PrefixInvariant.quotient_le {numerator divisor remaining quotient remainder : Nat}
    (invariant : PrefixInvariant numerator divisor remaining quotient remainder) :
    quotient ≤ numerator := by
  have positive : 0 < divisor := Nat.zero_lt_of_lt invariant.2
  have product : quotient ≤ divisor * quotient := Nat.le_mul_of_pos_left quotient positive
  have prefixBound := Nat.div_le_self numerator (2 ^ remaining)
  have prefixValue := invariant.1
  omega

theorem PrefixInvariant.finish {numerator divisor quotient remainder : Nat}
    (invariant : PrefixInvariant numerator divisor 0 quotient remainder) :
    quotient = numerator / divisor ∧ remainder = numerator % divisor := by
  have equality : divisor * quotient + remainder = numerator := by simpa using invariant.1
  have quotientEq : numerator / divisor = quotient :=
    Nat.div_eq_of_lt_le (by nlinarith [equality]) (by nlinarith [equality, invariant.2])
  have split := Nat.div_add_mod numerator divisor
  rw [quotientEq] at split
  exact ⟨quotientEq.symm, by omega⟩

theorem limbValue_lt_width (digits : List Nat) (valid : ValidLimbs digits) :
    limbValue digits < 2 ^ (32 * digits.length) := by
  simpa only [limbBase, ← pow_mul] using limbValue_lt_pow digits valid

theorem boundary_lengths (numerator divisor remaining numeratorBits divisorBits : Nat)
    (quotientDigits remainderDigits divisorDigits : List Nat)
    (qCanonical : quotientDigits ≠ [] → quotientDigits.getLast! ≠ 0)
    (rCanonical : remainderDigits ≠ [] → remainderDigits.getLast! ≠ 0)
    (dCanonical : divisorDigits ≠ [] → divisorDigits.getLast! ≠ 0)
    (divisorValue : limbValue divisorDigits = divisor)
    (numeratorBound : numerator ≤ 2 ^ numeratorBits) (divisorBound : divisor ≤ 2 ^ divisorBits)
    (invariant : PrefixInvariant numerator divisor remaining
      (limbValue quotientDigits) (limbValue remainderDigits)) :
    quotientDigits.length ≤ numeratorBits / 32 + 1 ∧
      remainderDigits.length ≤ divisorBits / 32 + 1 ∧
      divisorDigits.length ≤ divisorBits / 32 + 1 := by
  refine ⟨LimbCapacity.length_le_of_le_pow quotientDigits numeratorBits qCanonical
    (invariant.quotient_le.trans numeratorBound), ?_, ?_⟩
  · exact LimbCapacity.length_le_of_le_pow remainderDigits divisorBits rCanonical
      (invariant.2.le.trans divisorBound)
  · apply LimbCapacity.length_le_of_le_pow divisorDigits divisorBits dCanonical
    rw [divisorValue]
    exact divisorBound

theorem shifted_remainder_length (digits : List Nat) (divisor carry divisorBits : Nat)
    (valid : ValidLimbs digits) (canonical : digits ≠ [] → digits.getLast! ≠ 0)
    (small : limbValue digits < divisor) (bounded : divisor ≤ 2 ^ divisorBits) (bit : carry < 2) :
    (shiftedDigits digits carry).length ≤ divisorBits / 32 + 1 := by
  have value : limbValue (shiftedDigits digits carry) < 2 ^ (divisorBits + 1) := by
    rw [shiftedDigits_value digits carry valid bit]
    rw [pow_succ]
    omega
  have result := LimbCapacity.length_le_of_lt_pow (shiftedDigits digits carry) (divisorBits + 1)
    (shiftedDigits_canonical digits carry valid bit canonical) value
  omega

theorem headDigits_length (state : State) (digits : List Nat) (divisor divisorBits : Nat)
    (stored : Stores state remainderAddress false digits)
    (small : limbValue digits < divisor) (bounded : divisor ≤ 2 ^ divisorBits) :
    (headDigits state digits).length ≤ divisorBits / 32 + 1 :=
  shifted_remainder_length digits divisor (selectedBit state).toNat divisorBits stored.2.2.2.1
    stored.2.2.2.2.2.1 small bounded (selectedBit_lt_two state)

end HermiteSVP.RiscvCandidate.ProgramDiv
