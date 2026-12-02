import RiscvCandidate.ProgramDivCall
import RiscvCandidate.ProgramMulCall
import RiscvCandidate.MainPrimitives

/-! Operand widths and cycle allowances by active swap index. -/
namespace HermiteSVP.RiscvCandidate

def gramDetBits (i : Nat) : Nat := 35 * i
def swapDetBits (k denBits i : Nat) : Nat := if i = k then denBits else gramDetBits i

def swapCoefficientBits (k denBits column : Nat) : Nat :=
  (38 + swapDetBits k denBits column + swapDetBits k denBits (column+1)) / 2

def swapNumeratorBits (d a p b : Nat) : Nat := max (d + a) (p + b) + 1

def swapPreviousNumeratorBits (k denBits : Nat) : Nat :=
  swapNumeratorBits (gramDetBits (k - 1)) (swapCoefficientBits k denBits k)
    (denBits-1) (swapCoefficientBits k denBits (k- 1))

def swapCurrentNumeratorBits (k denBits : Nat) : Nat :=
  swapNumeratorBits (gramDetBits (k + 1)) (swapCoefficientBits k denBits (k- 1))
    (denBits-1) (swapCoefficientBits k denBits k)

def swapPivotDivisionBudget (k denBits : Nat) : Nat :=
  ProgramDiv.divisionCallBudgetWithQuotient (2*denBits) denBits denBits

def swapProductBudget (firstBits secondBits : Nat) : Nat :=
  ProgramMul.multiplicationCallBudget (firstBits / 32 + 1) (secondBits / 32 + 1)

def swapLaterPreviousBudget (k denBits : Nat) : Nat :=
  swapProductBudget (gramDetBits (k - 1)) (swapCoefficientBits k denBits k) +
    swapProductBudget (denBits-1) (swapCoefficientBits k denBits (k- 1)) +
    ProgramDiv.divisionCallBudgetWithQuotient (swapPreviousNumeratorBits k denBits) denBits (swapCoefficientBits k denBits (k-1)) +
    MainExecution.addSubCallBudget (swapPreviousNumeratorBits k denBits) + 22

def swapLaterCurrentBudget (k denBits : Nat) : Nat :=
  swapProductBudget (gramDetBits (k + 1)) (swapCoefficientBits k denBits (k- 1)) +
    swapProductBudget (denBits-1) (swapCoefficientBits k denBits k) +
    ProgramDiv.divisionCallBudgetWithQuotient (swapCurrentNumeratorBits k denBits) denBits (swapCoefficientBits k denBits k) +
    MainExecution.addSubCallBudget (swapCurrentNumeratorBits k denBits) + 22

def swapLaterCopyBudget (k denBits : Nat) : Nat :=
  2 * MainExecution.copyCallBudget (swapCoefficientBits k denBits (k-1)) +
    2 * MainExecution.copyCallBudget (swapCoefficientBits k denBits k) + 28

def swapPivotCopyBudget (denBits : Nat) : Nat :=
  2 * MainExecution.copyCallBudget denBits +
    MainExecution.copyCallBudget (denBits-1) + 4*10

def swapLaterIterationBudget (k denBits : Nat) : Nat :=
  swapLaterPreviousBudget k denBits + swapLaterCurrentBudget k denBits + swapLaterCopyBudget k denBits + 2

/-- Exchange of the two basis rows (19-bit coordinates) and of the two
coefficient prefixes before column `k-1` (210-bit entries), both loop entries included. -/
def swapRowsBudget (n k : Nat) : Nat := 4 + 69 * n + 177 * (k - 1)

def swapContinuationBudget (n k denBits : Nat) : Nat :=
  swapPivotDivisionBudget k denBits + swapPivotCopyBudget denBits + swapRowsBudget n k + 6 + swapLaterIterationBudget k denBits * (n - (k + 1))

end HermiteSVP.RiscvCandidate
