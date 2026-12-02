import RiscvCandidate.ReductionDividendBounds
import RiscvCandidate.ProgramDivCall
import RiscvCandidate.MainPrimitives

/-! Cycle allowances by active row and source column in the descending sweep. -/
namespace HermiteSVP.RiscvCandidate

def reductionDividendBits (rank index : Nat) : Nat := reductionCoefficientBits rank index + 2
def reductionDivisorBits (index : Nat) : Nat := 35 * index + 1

def reductionDivisionBudget (rank index : Nat) : Nat :=
  ProgramDiv.divisionCallBudgetWithQuotient (reductionDividendBits rank index) (reductionDivisorBits index) (reductionPrefixBits rank index)

def coordinateSourceBits (coefficients : Bool) : Nat := if coefficients then 210 else 19

def coordinateUpdateBits (coefficients : Bool) : Nat := if coefficients then 239 else 52

def coordinateCycleBudget (coefficients : Bool) : Nat := if coefficients then 764 else 332

def reductionRowBudget (column : Nat) : Nat :=
  334 * 8 + 766 * column + 837

def reductionProbeBudget (rank index : Nat) : Nat :=
  MainExecution.addSubCallBudget (reductionCoefficientBits rank index) +
    10 * ((reductionCoefficientBits rank index + 1) / 32 + 1) + 26

def reductionQuotientPrepBudget (rank index : Nat) : Nat :=
  MainExecution.addSubCallBudget (reductionCoefficientBits rank index + 1) +
    MainExecution.addSubCallBudget (35 * index) + 18

def reductionColumnCycleBudget (rank column : Nat) : Nat :=
  reductionDivisionBudget rank (column + 1) + reductionRowBudget column +
    reductionQuotientPrepBudget rank (column+1) + reductionProbeBudget rank (column+1) + 4

def reductionSweepBudget (rank : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => reductionSweepBudget rank count + reductionColumnCycleBudget rank count

theorem reductionDividendBits_le {rank index : Nat} (hr : rank ≤ 7) (hi : index ≤ 8) :
    reductionDividendBits rank index ≤ 5506 := by
  unfold reductionDividendBits reductionCoefficientBits reductionPrefixBits reductionInitialBits
  omega

end HermiteSVP.RiscvCandidate
