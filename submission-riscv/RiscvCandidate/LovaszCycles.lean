import RiscvCandidate.MainPrimitives

namespace HermiteSVP.RiscvCandidate

def lovaszProductBits (k : Nat) : Nat := 70 * k
def lovaszCompareBits (k : Nat) : Nat := lovaszProductBits k + 8

def lovaszMulBudget (a b : Nat) : Nat :=
  ProgramMul.multiplicationCallBudget (a / 32 + 1) (b / 32 + 1) + 12

def lovaszArithmeticBudget (k : Nat) : Nat :=
  lovaszMulBudget (35 * (k + 1)) (35 * (k - 1)) +
  lovaszMulBudget (35 * k - 1) (35 * k - 1) +
  (MainExecution.addSubCallBudget (lovaszProductBits k) + 4) +
  lovaszMulBudget (lovaszProductBits k + 1) 7 +
  lovaszMulBudget (35 * k) (35 * k) +
  (ProgramMul.multiplicationCallBudget (lovaszProductBits k / 32 + 1) (7 / 32 + 1) + 40)

def lovaszCompareBudget (k : Nat) : Nat := 10 * (lovaszCompareBits k / 32 + 1) + 11

def outerLovaszBudget (k : Nat) : Nat := 6 + lovaszArithmeticBudget k + lovaszCompareBudget k

end HermiteSVP.RiscvCandidate
