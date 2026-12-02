import RiscvCandidate.ProgramDivLoop

namespace HermiteSVP.RiscvCandidate.ProgramDiv

/-- The selector needs fewer instructions when the divisor length alone
rules out packing. -/
def fallbackDispatchBudget (divisorLength : Nat) : Nat :=
  if divisorLength ≤ 2 then 6 else 4

def selectedWidthBudget (numeratorBits quotientBits divisorLength : Nat) : Nat :=
  let numCap := phaseNumeratorCap numeratorBits quotientBits divisorLength
  if divisorLength ≤ 2 ∧ numCap ≤ 2 then 48
  else max (if divisorLength ≤ 2 then 48 else 0)
    (fallbackDispatchBudget divisorLength +
      phaseBudget numCap divisorLength numeratorBits quotientBits (widthCutoff numCap divisorLength))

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
  · exact le_max_left _ _

theorem selected_fallback {numerator divisor numeratorBits quotientBits : Nat}
    (bounded : numerator ≤ phaseNumeratorCap numeratorBits quotientBits divisor)
    (wide : 2 < divisor ∨ 2 < numerator) :
    fallbackDispatchBudget divisor +
      phaseBudget numerator divisor numeratorBits quotientBits (widthCutoff numerator divisor) ≤
      selectedWidthBudget numeratorBits quotientBits divisor := by
  dsimp only [selectedWidthBudget]
  have exclude : ¬(divisor≤2 ∧ phaseNumeratorCap numeratorBits quotientBits divisor≤2) := by
    rintro ⟨d,n⟩
    omega
  rw [if_neg exclude]
  exact (Nat.add_le_add_left (phaseBudget_mono_left bounded) _).trans (le_max_right _ _)

end HermiteSVP.RiscvCandidate.ProgramDiv
