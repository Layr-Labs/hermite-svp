import RiscvCandidate.MainPrimitives

namespace HermiteSVP.RiscvCandidate

def lovaszProductBits (k : Nat) : Nat := 70 * k
def lovaszCompareBits (k : Nat) : Nat := lovaszProductBits k + 8

def lovaszMulBudget (a b : Nat) : Nat :=
  ProgramMul.multiplicationCallBudget (a / 32 + 1) (b / 32 + 1) + 12

def lovaszArithmeticBudget (k : Nat) : Nat :=
  lovaszMulBudget (35 * (k + 1)) (35 * (k - 1)) +
  lovaszMulBudget (35 * k - 1) (35 * k - 1) +
  (MainExecution.addSubCallBudget (lovaszProductBits k) + 4) + 1 +
  lovaszMulBudget (35 * k) (35 * k)

/-- The fused test block: one signed-carry digit pass over both operands. -/
def lovaszCompareBudget (k : Nat) : Nat := 36 + 15 * ((lovaszProductBits k + 1) / 32 + 1)

def outerLovaszBudget (k : Nat) : Nat := 6 + lovaszArithmeticBudget k + lovaszCompareBudget k

end HermiteSVP.RiscvCandidate
