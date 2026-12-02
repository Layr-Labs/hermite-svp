import RiscvCandidate.ReductionDividendBounds
import RiscvCandidate.ProgramDivCall
import RiscvCandidate.MainPrimitives

/-! Cycle allowances by active row and source column in the descending sweep. -/
namespace HermiteSVP.RiscvCandidate

def reductionDividendBits (rank index : Nat) : Nat := reductionCoefficientBits rank index + 2
def reductionDivisorBits (index : Nat) : Nat := 35 * index + 1

def reductionDivisionBudget (rank index : Nat) : Nat :=
  ProgramDiv.divisionCallBudgetWithQuotient (reductionDividendBits rank index) (reductionDivisorBits index) (reductionPrefixBits rank index)

/-- Magnitude exponent of the source coordinate at a column: 19 bits for basis
coordinates, and half of the column's Gram determinant cap for coefficients. -/
def coordinateSourceBits (coefficients : Bool) (col : Nat) : Nat :=
  if coefficients then 35 * col + 34 else 19

/-- Magnitude exponent of both the updated target and the quotient product. -/
def coordinateUpdateBits (coefficients : Bool) (col : Nat) : Nat :=
  if coefficients then 35 * col + 62 else 52

/-- Basis coordinates are updated in registers (`MainReduceBasisFast`); scaled
coefficients use the multiply/subtract/copy calls. -/
def coordinateCycleBudget (coefficients : Bool) (col : Nat) : Nat :=
  if coefficients then
    23 + ProgramMul.multiplicationCallBudget 1 (coordinateSourceBits coefficients col / 32 + 1) +
      MainExecution.addSubCallBudget (coordinateUpdateBits coefficients col) +
      MainExecution.copyCallBudget (coordinateUpdateBits coefficients col + 1)
  else 68

/-- Cycles of the first `count` coordinate updates of one row sweep. -/
def rowPrefixCost (coefficients : Bool) : Nat → Nat
  | 0 => 0
  | count + 1 => rowPrefixCost coefficients count + (coordinateCycleBudget coefficients count + 2)

theorem rowPrefixCost_basis (count : Nat) : rowPrefixCost false count = 70 * count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [rowPrefixCost, ih]
    have each : coordinateCycleBudget false count = 68 := by
      simp [coordinateCycleBudget, coordinateSourceBits, coordinateUpdateBits,
        ProgramMul.multiplicationCallBudget, ProgramMul.coreCycles,
        MainExecution.addSubCallBudget, MainExecution.copyCallBudget]
    omega

/-- Final update `ν[k][j] -= q·d_(j+1)` of one reduction column. -/
def pivotCycleBudget (divisorBits updateBits : Nat) : Nat :=
  21 + ProgramMul.multiplicationCallBudget 1 (divisorBits / 32 + 1) +
    MainExecution.addSubCallBudget updateBits + MainExecution.copyCallBudget (updateBits + 1)

def reductionRowBudget (column : Nat) : Nat :=
  70 * 8 + rowPrefixCost true column + 3 +
    pivotCycleBudget (35 * (column + 1)) (35 * (column + 1) + 27)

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

def reductionNoopBudget (rank : Nat) : Nat → Nat
  | 0 => 0
  | count+1 => reductionNoopBudget rank count + (reductionProbeBudget rank (count+1) + 4)

theorem reductionNoopBudget_le (rank count : Nat) :
    reductionNoopBudget rank count ≤ reductionSweepBudget rank count := by
  induction count with
  | zero => exact le_rfl
  | succ count earlier =>
    rw [reductionNoopBudget,reductionSweepBudget]
    unfold reductionColumnCycleBudget
    omega

def pricedReductionColumn (rank column : Nat) (skip : Bool) : Nat :=
  if skip then reductionProbeBudget rank (column+1) + 4 else reductionColumnCycleBudget rank column

def pricedReductionSweep (rank count : Nat) (skip : Bool) : Nat :=
  if skip then reductionNoopBudget rank count else reductionSweepBudget rank count

theorem pricedReductionSweep_succ (rank count : Nat) (skip : Bool) :
    pricedReductionSweep rank (count+1) skip =
      pricedReductionSweep rank count skip + pricedReductionColumn rank count skip := by
  cases skip <;> rfl

def reductionCredit (rank : Nat) : Nat :=
  reductionSweepBudget rank rank - reductionNoopBudget rank rank

def guaranteedRetreatCredit (rank : Nat) : Nat :=
  if 1 < rank then reductionCredit (rank-1) else 0

theorem reductionDividendBits_le {rank index : Nat} (hr : rank ≤ 7) (hi : index ≤ 8) :
    reductionDividendBits rank index ≤ 5506 := by
  unfold reductionDividendBits reductionCoefficientBits reductionPrefixBits reductionInitialBits reductionGrowthBits
  omega

end HermiteSVP.RiscvCandidate
