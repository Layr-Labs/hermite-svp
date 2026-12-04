import RiscvCandidate.ProgramDivBounds

namespace HermiteSVP.RiscvCandidate.ProgramDiv
open Riscv ProgramMemory

def seedCount (numerator divisor : List Nat) : Nat :=
  min numerator.length (divisor.length-1)

def seedSkip (numerator divisor : List Nat) : Nat :=
  numerator.length - seedCount numerator divisor

def seedDigits (numerator divisor : List Nat) : List Nat :=
  numerator.drop (seedSkip numerator divisor)

theorem seedSkip_eq (numerator divisor : List Nat) :
    seedSkip numerator divisor = numerator.length+1-divisor.length ∨
      divisor.length = 0 := by
  unfold seedSkip seedCount
  omega

theorem seedDigits_length (numerator divisor : List Nat) :
    (seedDigits numerator divisor).length = seedCount numerator divisor := by
  have cap : seedCount numerator divisor ≤ numerator.length := min_le_left _ _
  simp only [seedDigits, List.length_drop, seedSkip]
  omega

theorem seedDigits_valid (numerator divisor : List Nat) (valid : ValidLimbs numerator) :
    ValidLimbs (seedDigits numerator divisor) := by
  intro d member
  apply valid d
  exact List.mem_of_mem_drop member

theorem seedDigits_canonical (numerator divisor : List Nat)
    (canonical : numerator ≠ [] → numerator.getLast! ≠ 0) :
    seedDigits numerator divisor ≠ [] → (seedDigits numerator divisor).getLast! ≠ 0 := by
  intro nonempty
  have sourceNonempty : numerator ≠ [] := by
    intro empty
    simp [seedDigits, empty] at nonempty
  have append : numerator.take (seedSkip numerator divisor) ++ seedDigits numerator divisor = numerator :=
    List.take_append_drop _ _
  have same : numerator.getLast? = (seedDigits numerator divisor).getLast? := by
    have source := List.getLast?_append
      (l := numerator.take (seedSkip numerator divisor)) (l' := seedDigits numerator divisor)
    rw [append] at source
    rw [source]
    cases found : (seedDigits numerator divisor).getLast? with
    | none => exact False.elim (nonempty (by simpa using found))
    | some value => rfl
  simpa only [List.getLast!_eq_getLast?_getD, same] using canonical sourceNonempty

theorem seedDigits_value (numerator divisor : List Nat) (valid : ValidLimbs numerator) :
    limbValue (seedDigits numerator divisor) = limbValue numerator / 2^(32*seedSkip numerator divisor) := by
  let skip := seedSkip numerator divisor
  have room : skip ≤ numerator.length := Nat.sub_le _ _
  have width : (numerator.take skip).length = skip := by rw [List.length_take, Nat.min_eq_left room]
  have fits : limbValue (numerator.take skip) < 2^(32*skip) := by
    have h := limbValue_lt_width (numerator.take skip) (fun d member => valid d (List.mem_of_mem_take member))
    simpa only [width] using h
  have split := limbValue_append (numerator.take skip) (numerator.drop skip)
  rw [List.take_append_drop, width, limbBase, ← pow_mul] at split
  change limbValue (numerator.drop skip) = limbValue numerator / 2^(32*skip)
  rw [split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt fits, Nat.zero_add]

theorem seedDigits_invariant (numerator divisor : List Nat)
    (valid : ValidLimbs numerator)
    (canonical : divisor ≠ [] → divisor.getLast! ≠ 0)
    (positive : 0 < limbValue divisor) :
    PrefixInvariant (limbValue numerator) (limbValue divisor) (32 * seedSkip numerator divisor)
      0 (limbValue (seedDigits numerator divisor)) := by
  have nonempty : divisor ≠ [] := by
    intro empty
    simp [empty, limbValue] at positive
  have divisorLower : 2 ^ (32 * (divisor.length - 1)) ≤ limbValue divisor := by
    simpa only [limbBase, ← pow_mul] using LimbCapacity.high_power_le_value divisor nonempty canonical
  have short : seedCount numerator divisor ≤ divisor.length - 1 := min_le_right _ _
  constructor
  · simpa only [Nat.mul_zero, Nat.zero_add] using seedDigits_value numerator divisor valid
  · apply (limbValue_lt_width _ (seedDigits_valid numerator divisor valid)).trans_le
    rw [seedDigits_length]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans divisorLower

end HermiteSVP.RiscvCandidate.ProgramDiv
