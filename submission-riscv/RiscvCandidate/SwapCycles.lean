import RiscvCandidate.ProgramDivCall
import RiscvCandidate.ProgramMulCall

/-! Operand widths and cycle allowances by active swap index. -/
namespace HermiteSVP.RiscvCandidate

def gramDetBits (i : Nat) : Nat := 35 * i
def swapPivotCoefficientBits (k : Nat) : Nat := gramDetBits k - 1

def swapCoefficientBits (column : Nat) : Nat :=
  gramDetBits (column + 1) + (38 + gramDetBits column + 1) / 2

def swapPivotNumeratorBits (k : Nat) : Nat := 70 * k + 1

def swapNumeratorBits (d a p b : Nat) : Nat := max (d + a) (p + b) + 1

def swapPreviousNumeratorBits (k : Nat) : Nat :=
  swapNumeratorBits (gramDetBits (k - 1)) (swapCoefficientBits k)
    (swapPivotCoefficientBits k) (swapCoefficientBits (k - 1))

def swapCurrentNumeratorBits (k : Nat) : Nat :=
  swapNumeratorBits (gramDetBits (k + 1)) (swapCoefficientBits (k - 1))
    (swapPivotCoefficientBits k) (swapCoefficientBits k)

def swapPivotDivisionBudget (k : Nat) : Nat :=
  ProgramDiv.divisionCallBudget (swapPivotNumeratorBits k) (gramDetBits k)

def swapProductBudget (firstBits secondBits : Nat) : Nat :=
  ProgramMul.multiplicationCallBudget (firstBits / 32 + 1) (secondBits / 32 + 1)

def swapLaterPreviousBudget (k : Nat) : Nat :=
  swapProductBudget (gramDetBits (k - 1)) (swapCoefficientBits k) +
    swapProductBudget (swapPivotCoefficientBits k) (swapCoefficientBits (k - 1)) +
    ProgramDiv.divisionCallBudget (swapPreviousNumeratorBits k) (gramDetBits k) + 6519

def swapLaterCurrentBudget (k : Nat) : Nat :=
  swapProductBudget (gramDetBits (k + 1)) (swapCoefficientBits (k - 1)) +
    swapProductBudget (swapPivotCoefficientBits k) (swapCoefficientBits k) +
    ProgramDiv.divisionCallBudget (swapCurrentNumeratorBits k) (gramDetBits k) + 6519

def swapLaterIterationBudget (k : Nat) : Nat :=
  swapLaterPreviousBudget k + swapLaterCurrentBudget k + 6206

def swapContinuationBudget (n k : Nat) : Nat :=
  swapPivotDivisionBudget k + 78006 + swapLaterIterationBudget k * (n - (k + 1))

end HermiteSVP.RiscvCandidate
