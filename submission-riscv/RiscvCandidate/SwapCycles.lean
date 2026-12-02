import RiscvCandidate.ProgramDivCall
import RiscvCandidate.ProgramMulCall
import RiscvCandidate.MainPrimitives

/-! Operand widths and cycle allowances by active swap index. -/
namespace HermiteSVP.RiscvCandidate

def gramDetBits (i : Nat) : Nat := 35 * i
def swapPivotCoefficientBits (k : Nat) : Nat := gramDetBits k - 1

def swapCoefficientBits (column : Nat) : Nat :=
  gramDetBits column + 37

def swapPivotNumeratorBits (k : Nat) : Nat := 70 * k + 1

def swapNumeratorBits (d a p b : Nat) : Nat := max (d + a) (p + b) + 1

def swapPreviousNumeratorBits (k : Nat) : Nat :=
  swapNumeratorBits (gramDetBits (k - 1)) (swapCoefficientBits k)
    (swapPivotCoefficientBits k) (swapCoefficientBits (k - 1))

def swapCurrentNumeratorBits (k : Nat) : Nat :=
  swapNumeratorBits (gramDetBits (k + 1)) (swapCoefficientBits (k - 1))
    (swapPivotCoefficientBits k) (swapCoefficientBits k)

def swapPivotDivisionBudget (k denBits : Nat) : Nat :=
  ProgramDiv.divisionCallBudgetWithQuotient (swapPivotNumeratorBits k) denBits (gramDetBits k)

def swapProductBudget (firstBits secondBits : Nat) : Nat :=
  ProgramMul.multiplicationCallBudget (firstBits / 32 + 1) (secondBits / 32 + 1)

def swapLaterPreviousBudget (k denBits : Nat) : Nat :=
  swapProductBudget (gramDetBits (k - 1)) (swapCoefficientBits k) +
    swapProductBudget (swapPivotCoefficientBits k) (swapCoefficientBits (k - 1)) +
    ProgramDiv.divisionCallBudgetWithQuotient (swapPreviousNumeratorBits k) denBits (swapCoefficientBits (k-1)) +
    MainExecution.addSubCallBudget (swapPreviousNumeratorBits k) + 22

def swapLaterCurrentBudget (k denBits : Nat) : Nat :=
  swapProductBudget (gramDetBits (k + 1)) (swapCoefficientBits (k - 1)) +
    swapProductBudget (swapPivotCoefficientBits k) (swapCoefficientBits k) +
    ProgramDiv.divisionCallBudgetWithQuotient (swapCurrentNumeratorBits k) denBits (swapCoefficientBits k) +
    MainExecution.addSubCallBudget (swapCurrentNumeratorBits k) + 22

def swapLaterCopyBudget (k : Nat) : Nat :=
  2 * MainExecution.copyCallBudget (swapCoefficientBits (k-1)) +
    2 * MainExecution.copyCallBudget (swapCoefficientBits k) + 28

def swapPivotCopyBudget (k : Nat) : Nat :=
  2 * MainExecution.copyCallBudget (gramDetBits k) +
    MainExecution.copyCallBudget (swapPivotCoefficientBits k) + 4*10

def swapLaterIterationBudget (k denBits : Nat) : Nat :=
  swapLaterPreviousBudget k denBits + swapLaterCurrentBudget k denBits + swapLaterCopyBudget k + 2

def swapContinuationBudget (n k denBits : Nat) : Nat :=
  swapPivotDivisionBudget k denBits + swapPivotCopyBudget k + 73334 + swapLaterIterationBudget k denBits * (n - (k + 1))

end HermiteSVP.RiscvCandidate
