import RiscvCandidate.ReductionDividendBounds
import RiscvCandidate.ProgramDivCall

/-! Cycle allowances by active row and source column in the descending sweep. -/
namespace HermiteSVP.RiscvCandidate

def reductionDividendBits (rank index : Nat) : Nat := reductionCoefficientBits rank index + 2
def reductionDivisorBits (index : Nat) : Nat := 35 * index + 1

def reductionDivisionBudget (rank index : Nat) : Nat :=
  ProgramDiv.divisionCallBudgetWithQuotient (reductionDividendBits rank index) (reductionDivisorBits index) 29

def reductionRowBudget (column : Nat) : Nat :=
  8736 * (8 + column) + 8445

def reductionColumnCycleBudget (rank column : Nat) : Nat :=
  reductionDivisionBudget rank (column + 1) + reductionRowBudget column + 22116

def reductionSweepBudget (rank : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => reductionSweepBudget rank count + reductionColumnCycleBudget rank count

theorem reductionDividendBits_le {rank index : Nat} (hr : rank ≤ 7) (hi : index ≤ 8) :
    reductionDividendBits rank index ≤ 5506 := by
  unfold reductionDividendBits reductionCoefficientBits reductionPrefixBits reductionInitialBits
  omega

end HermiteSVP.RiscvCandidate
