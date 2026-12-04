import RiscvCandidate.ProgramDivLoop

namespace HermiteSVP.RiscvCandidate.ProgramDiv

/-- The selector needs fewer instructions when the divisor length alone
rules out packing. -/
def fallbackDispatchBudget (divisorLength : Nat) : Nat :=
  if divisorLength ≤ 2 then 7 else 4

def longSingleLimbBudget (length : Nat) : Nat := 25+25*length

def normalizedEstimateBudget (length : Nat) : Nat := 128+40*length

def radixLongBudget (numerator divisor : Nat) : Nat :=
  let slots := numerator+1-divisor
  145+6*numerator+8*(slots+divisor)+(62+41*divisor)*slots

theorem radixLongBudget_mono (divisor : Nat) : Monotone (radixLongBudget · divisor) := by
  intro smaller larger order
  have slots : smaller+1-divisor ≤ larger+1-divisor := by omega
  have cost := Nat.mul_le_mul_left (62+41*divisor) slots
  dsimp only [radixLongBudget]
  omega

def selectedWidthBudget (numeratorBits quotientBits divisorLength : Nat) : Nat :=
  let numCap := phaseNumeratorCap numeratorBits quotientBits divisorLength
  if divisorLength ≤ 2 ∧ numCap ≤ 2 then 48
  else if divisorLength=1 then longSingleLimbBudget numCap
  else if quotientBits ≤ 30 then normalizedEstimateBudget divisorLength
  else max (normalizedEstimateBudget divisorLength) (radixLongBudget numCap divisorLength)

def selectedLoopBudget (numeratorBits divisorBits quotientBits : Nat) : Nat :=
  (Finset.range (divisorBits / 32 + 1)).sup
      (fun i => selectedWidthBudget numeratorBits quotientBits (i+1)) + 3*(quotientBits/32+1)

theorem selected_le_loop {numeratorBits divisorBits quotientBits divisorLength : Nat}
    (inside : divisorLength ≤ divisorBits/32+1) (positive : 0 < divisorLength) :
    selectedWidthBudget numeratorBits quotientBits divisorLength ≤
      (Finset.range (divisorBits/32+1)).sup
        (fun i => selectedWidthBudget numeratorBits quotientBits (i+1)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  apply Finset.le_sup (f := fun j : Nat => selectedWidthBudget numeratorBits quotientBits (j+1))
  exact Finset.mem_range.mpr (by omega)

theorem selected_packed (numeratorBits quotientBits divisorLength : Nat) (short : divisorLength ≤ 2) :
    48 ≤ selectedWidthBudget numeratorBits quotientBits divisorLength := by
  dsimp only [selectedWidthBudget]
  split
  · exact le_rfl
  · rename_i wide
    split
    · unfold longSingleLimbBudget
      omega
    · split
      · unfold normalizedEstimateBudget; omega
      · exact (by unfold normalizedEstimateBudget; omega : 48 ≤ normalizedEstimateBudget divisorLength).trans (le_max_left _ _)

theorem selected_long {numerator numeratorBits quotientBits : Nat}
    (bounded : numerator ≤ phaseNumeratorCap numeratorBits quotientBits 1)
    (wide : 2 < numerator) :
    longSingleLimbBudget numerator ≤ selectedWidthBudget numeratorBits quotientBits 1 := by
  dsimp only [selectedWidthBudget]
  have notShort : ¬ (1 ≤ 2 ∧ phaseNumeratorCap numeratorBits quotientBits 1 ≤ 2) := by omega
  rw [if_neg notShort,if_pos rfl]
  unfold longSingleLimbBudget
  omega


theorem selected_normalized {numerator divisor numeratorBits quotientBits : Nat}
    (bounded : numerator ≤ phaseNumeratorCap numeratorBits quotientBits divisor)
    (wide : 2 < divisor ∨ 2 < numerator) (notSingle : divisor ≠ 1) :
    normalizedEstimateBudget divisor ≤ selectedWidthBudget numeratorBits quotientBits divisor := by
  dsimp only [selectedWidthBudget]
  have exclude : ¬(divisor≤2 ∧ phaseNumeratorCap numeratorBits quotientBits divisor≤2) := by
    rintro ⟨d,n⟩
    omega
  rw [if_neg exclude,if_neg notSingle]
  split
  · exact le_rfl
  · exact le_max_left _ _

theorem selected_radixLong {numerator divisor numeratorBits quotientBits : Nat}
    (bounded : numerator ≤ phaseNumeratorCap numeratorBits quotientBits divisor)
    (wide : 2 < divisor ∨ 2 < numerator) (notSingle : divisor ≠ 1) (large : ¬quotientBits ≤ 30) :
    radixLongBudget numerator divisor ≤ selectedWidthBudget numeratorBits quotientBits divisor := by
  dsimp only [selectedWidthBudget]
  have exclude : ¬(divisor≤2 ∧ phaseNumeratorCap numeratorBits quotientBits divisor≤2) := by
    rintro ⟨d,n⟩
    omega
  rw [if_neg exclude,if_neg notSingle,if_neg large]
  exact (radixLongBudget_mono divisor bounded).trans (le_max_right _ _)

end HermiteSVP.RiscvCandidate.ProgramDiv
