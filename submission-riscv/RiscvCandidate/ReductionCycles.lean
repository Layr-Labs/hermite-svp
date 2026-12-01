import RiscvCandidate.ReductionDividendBounds
import RiscvCandidate.ProgramDivCall

/-! Cycle allowances by active row for the division in size reduction. -/
namespace HermiteSVP.RiscvCandidate

def reductionDividendBits (k : Nat) : Nat := reductionCoefficientBits k + 2
def reductionDivisorBits (k : Nat) : Nat := 35 * k + 1

def reductionDivisionBudget (k : Nat) : Nat :=
  ProgramDiv.divisionCallBudgetWithQuotient (reductionDividendBits k) (reductionDivisorBits k) 29

def reductionColumnCycleBudget (k : Nat) : Nat := reductionDivisionBudget k + 152865

theorem reductionDividendBits_le {k : Nat} (rank : k ≤ 7) : reductionDividendBits k ≤ 5506 := by
  interval_cases k <;> decide

end HermiteSVP.RiscvCandidate
