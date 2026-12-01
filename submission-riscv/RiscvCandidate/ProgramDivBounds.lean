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

def phaseCutoff (numeratorLength divisorLength : Nat) : Nat :=
  32 * (numeratorLength + 1 - divisorLength)

def phaseBudget (dividend divisor remaining : Nat) : Nat :=
  let cutoff := phaseCutoff dividend divisor
  (81 + 12 * divisor) * (remaining - cutoff) +
    (246 + 65 * divisor + 12 * (dividend + 1 - divisor)) * min remaining cutoff

theorem phaseBudget_step (dividend divisor bit : Nat) :
    phaseBudget dividend divisor (bit+1) = phaseBudget dividend divisor bit +
      (if bit < phaseCutoff dividend divisor then
        246 + 65 * divisor + 12 * (dividend + 1 - divisor) else 81 + 12 * divisor) := by
  unfold phaseBudget
  by_cases h : bit < phaseCutoff dividend divisor
  · have a : bit + 1 ≤ phaseCutoff dividend divisor := by omega
    simp [h, Nat.min_eq_left h.le, Nat.sub_eq_zero_of_le h.le,
      Nat.sub_eq_zero_of_le a, Nat.mul_add]
  · have a : phaseCutoff dividend divisor ≤ bit := by omega
    have b : phaseCutoff dividend divisor ≤ bit + 1 := by omega
    have succSub : bit + 1 - phaseCutoff dividend divisor =
        bit - phaseCutoff dividend divisor + 1 := by omega
    simp [h, Nat.min_eq_right a, Nat.min_eq_right b, succSub, Nat.mul_add]
    omega

theorem prefix_lt_of_bit_ge_cutoff {num bit left right : Nat}
    (numBound : num < 2 ^ (32 * left)) (late : phaseCutoff left right ≤ bit) :
    num / 2^bit < 2^(32*(right-1)) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [← pow_add]
  apply numBound.trans_le
  apply Nat.pow_le_pow_right (by decide)
  unfold phaseCutoff at late
  omega

theorem quotient_lt_of_divisor_length {num den remaining q r left right : Nat}
    (numBound : num < 2 ^ (32 * left)) (denBound : 2 ^ (32 * (right-1)) ≤ den)
    (inv : PrefixInvariant num den remaining q r) :
    q < 2 ^ phaseCutoff left right := by
  by_contra! bad
  have exponents : 32 * left ≤ 32 * (right-1) + phaseCutoff left right := by
    unfold phaseCutoff
    omega
  have wide : 2^(32*left) ≤ 2^(32*(right-1)) * 2^(phaseCutoff left right) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) exponents
  have prod := wide.trans (Nat.mul_le_mul denBound bad)
  have prefixEq := inv.1
  have prefixBound := Nat.div_le_self num (2^remaining)
  omega

theorem phaseBudget_mono_left {first second divisor : Nat}
    (ordered : first ≤ second) (positive : 0 < divisor) :
    phaseBudget first divisor (32 * first) ≤ phaseBudget second divisor (32 * second) := by
  have cutoff_mono : phaseCutoff first divisor ≤ phaseCutoff second divisor := by
    unfold phaseCutoff
    omega
  have cheap_mono : 32 * first - phaseCutoff first divisor ≤
      32 * second - phaseCutoff second divisor := by
    unfold phaseCutoff
    omega
  have expensive_mono : 246 + 65 * divisor + 12 * (first + 1 - divisor) ≤
      246 + 65 * divisor + 12 * (second + 1 - divisor) := by omega
  apply Nat.add_le_add (Nat.mul_le_mul_left _ cheap_mono)
  exact Nat.mul_le_mul expensive_mono (min_le_min (by omega) cutoff_mono)

def phaseSup (numeratorCap divisorCap : Nat) : Nat :=
  (Finset.range (divisorCap + 1)).sup fun divisor =>
    phaseBudget numeratorCap divisor (32 * numeratorCap)

theorem phaseBudget_le_sup {numerator divisor numeratorCap divisorCap : Nat}
    (ncap : numerator ≤ numeratorCap) (dcap : divisor ≤ divisorCap) (positive : 0 < divisor) :
    phaseBudget numerator divisor (32 * numerator) ≤ phaseSup numeratorCap divisorCap := by
  apply (phaseBudget_mono_left ncap positive).trans
  apply Finset.le_sup (f := fun divisor => phaseBudget numeratorCap divisor (32 * numeratorCap))
  simpa only [Finset.mem_range] using Nat.lt_succ_of_le dcap

end HermiteSVP.RiscvCandidate.ProgramDiv
