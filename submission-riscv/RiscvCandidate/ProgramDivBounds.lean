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

def widthCutoff (numeratorLength divisorLength : Nat) : Nat :=
  32 * (numeratorLength + 1 - divisorLength)

/-- Count bits whose prefix may reach the divisor's canonical limb length. -/
def phaseCutoff (dividend divisor numeratorBits quotientBits : Nat) : Nat :=
  min (widthCutoff dividend divisor)
    (min (numeratorBits + 1 - 32 * (divisor - 1)) (quotientBits + 33))

def expensiveBitBudget (dividend divisor divisorBits quotientBits : Nat) : Nat :=
  193 + 12 * divisor + 12 * min (dividend + 1 - divisor) (quotientBits / 32 + 1) +
    53 * max divisor (min (divisor + 1) (divisorBits / 32 + 1))

def phaseBudget (dividend divisor numeratorBits divisorBits quotientBits remaining : Nat) : Nat :=
  let cutoff := phaseCutoff dividend divisor numeratorBits quotientBits
  (81 + 12 * divisor) * (remaining - cutoff) +
    expensiveBitBudget dividend divisor divisorBits quotientBits * min remaining cutoff

theorem phaseBudget_step (dividend divisor numeratorBits divisorBits quotientBits bit : Nat) :
    phaseBudget dividend divisor numeratorBits divisorBits quotientBits (bit+1) =
      phaseBudget dividend divisor numeratorBits divisorBits quotientBits bit +
      (if bit < phaseCutoff dividend divisor numeratorBits quotientBits then
        expensiveBitBudget dividend divisor divisorBits quotientBits else 81 + 12 * divisor) := by
  unfold phaseBudget
  generalize phaseCutoff dividend divisor numeratorBits quotientBits = cutoff
  by_cases h : bit < cutoff
  · have a : bit + 1 ≤ cutoff := by omega
    simp [h, Nat.min_eq_left h.le, Nat.sub_eq_zero_of_le h.le,
      Nat.sub_eq_zero_of_le a, Nat.mul_add]
  · have a : cutoff ≤ bit := by omega
    have b : cutoff ≤ bit + 1 := by omega
    have succSub : bit + 1 - cutoff = bit - cutoff + 1 := by omega
    simp [h, Nat.min_eq_right a, Nat.min_eq_right b, succSub, Nat.mul_add]
    omega

theorem prefix_lt_of_bit_ge_cutoff {num bit left right : Nat}
    (numBound : num < 2 ^ (32 * left)) (late : widthCutoff left right ≤ bit) :
    num / 2^bit < 2^(32*(right-1)) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [← pow_add]
  apply numBound.trans_le
  apply Nat.pow_le_pow_right (by decide)
  unfold widthCutoff at late
  omega

theorem quotient_lt_of_divisor_length {num den remaining q r left right : Nat}
    (numBound : num < 2 ^ (32 * left)) (denBound : 2 ^ (32 * (right-1)) ≤ den)
    (inv : PrefixInvariant num den remaining q r) :
    q < 2 ^ widthCutoff left right := by
  by_contra! bad
  have exponents : 32 * left ≤ 32 * (right-1) + widthCutoff left right := by
    unfold widthCutoff
    omega
  have wide : 2^(32*left) ≤ 2^(32*(right-1)) * 2^(widthCutoff left right) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) exponents
  have prod := wide.trans (Nat.mul_le_mul denBound bad)
  have prefixEq := inv.1
  have prefixBound := Nat.div_le_self num (2^remaining)
  omega

theorem prefix_lt_of_quotient_bits {num den bit right bits : Nat}
    (denBound : den < 2 ^ (32 * right)) (denPositive : 0 < den)
    (bounded : num / den ≤ 2^bits) (late : bits + 33 ≤ bit) :
    num / 2^bit < 2^(32*(right-1)) := by
  have numBound : num < (2^bits+1)*den :=
    (Nat.div_lt_iff_lt_mul denPositive).mp (Nat.lt_succ_of_le bounded)
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  have first : 2^bits + 1 ≤ 2^(bits+1) := by
    rw [pow_succ]
    have one : 1 ≤ 2^bits := Nat.two_pow_pos _
    omega
  have second : (2^bits+1)*den ≤ 2^(bits+1) * 2^(32*right) :=
    Nat.mul_le_mul first denBound.le
  rw [← pow_add] at second ⊢
  exact numBound.trans_le (second.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem PrefixInvariant.quotient_le_div {num den rem q r : Nat}
    (inv : PrefixInvariant num den rem q r) : q ≤ num / den := by
  have pos := Nat.zero_lt_of_lt inv.2
  apply (Nat.le_div_iff_mul_le pos).mpr
  have eq := inv.1
  have h := Nat.div_le_self num (2^rem)
  rw [Nat.mul_comm]
  omega

theorem prefix_lt_of_num_bits {num bit right bits : Nat}
    (numBound : num ≤ 2 ^ bits) (late : bits + 1 - 32*(right-1) ≤ bit) :
    num / 2^bit < 2^(32*(right-1)) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [← pow_add]
  apply numBound.trans_lt
  exact Nat.pow_lt_pow_right (by decide) (by omega)


theorem phaseBudget_mono_left {first second divisor numeratorBits divisorBits quotientBits : Nat}
    (ordered : first ≤ second) :
    phaseBudget first divisor numeratorBits divisorBits quotientBits (widthCutoff first divisor) ≤
      phaseBudget second divisor numeratorBits divisorBits quotientBits (widthCutoff second divisor) := by
  have width_mono : widthCutoff first divisor ≤ widthCutoff second divisor := by
    unfold widthCutoff
    omega
  have cutoff_mono : phaseCutoff first divisor numeratorBits quotientBits ≤
      phaseCutoff second divisor numeratorBits quotientBits :=
    min_le_min width_mono le_rfl
  have cheap_mono : widthCutoff first divisor - phaseCutoff first divisor numeratorBits quotientBits ≤
      widthCutoff second divisor - phaseCutoff second divisor numeratorBits quotientBits := by
    unfold phaseCutoff
    omega
  have expensive_mono : expensiveBitBudget first divisor divisorBits quotientBits ≤
      expensiveBitBudget second divisor divisorBits quotientBits := by
    have limbs : min (first + 1 - divisor) (quotientBits / 32 + 1) ≤
        min (second + 1 - divisor) (quotientBits / 32 + 1) :=
      min_le_min (by omega) le_rfl
    unfold expensiveBitBudget
    omega
  exact Nat.add_le_add (Nat.mul_le_mul_left _ cheap_mono)
    (Nat.mul_le_mul expensive_mono (min_le_min width_mono cutoff_mono))

theorem numerator_length_from_quotient (numerator divisor : List Nat) (qBits : Nat)
    (numCanonical : numerator ≠ [] → numerator.getLast! ≠ 0)
    (denValid : ValidLimbs divisor) (denPositive : 0 < limbValue divisor)
    (bounded : limbValue numerator / limbValue divisor ≤ 2^qBits) :
    numerator.length ≤ divisor.length + (qBits+32)/32 := by
  have numBound : limbValue numerator < (2^qBits+1)*limbValue divisor :=
    (Nat.div_lt_iff_lt_mul denPositive).mp (Nat.lt_succ_of_le bounded)
  have next : 2^qBits+1 ≤ 2^(qBits+1) := by
    rw [pow_succ]
    have one := Nat.two_pow_pos qBits
    omega
  have widened := numBound.trans_le (Nat.mul_le_mul_right (limbValue divisor) next)
  have bound := widened.trans (Nat.mul_lt_mul_of_pos_left
    (limbValue_lt_width divisor denValid) (Nat.two_pow_pos (qBits+1)))
  rw [← pow_add] at bound
  have lengths := LimbCapacity.length_le_of_lt_pow numerator _ numCanonical bound
  omega

/-- The dividend fits both its own bit cap and the size implied by its quotient. -/
def phaseNumeratorCap (numeratorBits quotientBits divisorLength : Nat) : Nat :=
  min (numeratorBits / 32 + 1) (divisorLength + (quotientBits + 32) / 32)

def phaseSup (numeratorBits divisorBits quotientBits : Nat) : Nat :=
  (Finset.range (divisorBits / 32 + 1)).sup fun i =>
    let divisorLength := i+1
    let numeratorCap := phaseNumeratorCap numeratorBits quotientBits divisorLength
    phaseBudget numeratorCap divisorLength numeratorBits divisorBits quotientBits
      (widthCutoff numeratorCap divisorLength)

theorem phaseBudget_le_sup {numerator divisor numeratorBits divisorBits quotientBits : Nat}
    (ncap : numerator ≤ phaseNumeratorCap numeratorBits quotientBits divisor)
    (dcap : divisor ≤ divisorBits / 32 + 1) (positive : 0 < divisor) :
    phaseBudget numerator divisor numeratorBits divisorBits quotientBits (widthCutoff numerator divisor) ≤
      phaseSup numeratorBits divisorBits quotientBits := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : divisor ≠ 0)
  apply (phaseBudget_mono_left ncap).trans
  unfold phaseSup
  apply Finset.le_sup (f := fun (j : Nat) =>
    phaseBudget (phaseNumeratorCap numeratorBits quotientBits (j+1)) (j+1)
      numeratorBits divisorBits quotientBits
      (widthCutoff (phaseNumeratorCap numeratorBits quotientBits (j+1)) (j+1)))
  exact Finset.mem_range.mpr (by omega)

end HermiteSVP.RiscvCandidate.ProgramDiv
