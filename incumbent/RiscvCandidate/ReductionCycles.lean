import RiscvCandidate.ReductionDividendBounds
import RiscvCandidate.ProgramDivCall
import RiscvCandidate.MainPrimitives

/-! Cycle allowances by active row and source column in the descending sweep. -/
namespace HermiteSVP.RiscvCandidate

def reductionDividendBits (rank index : Nat) : Nat := reductionCoefficientBits rank index + 2
def reductionDivisorBits (index : Nat) : Nat := 35 * index + 1

/-- The probe-free nearest-quotient block after the probe (`NQDBlock.lean`): the length test,
`71 + 13·L` cycles for a divisor of `L ≤ ⌊35·index/32⌋ + 1` limbs, and the quotient test at 213. -/
def reductionDivisionBudget (_rank index : Nat) : Nat :=
  73 + 13 * (35 * index / 32 + 1)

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
  if coefficients then 73 + 25 * (coordinateUpdateBits coefficients col / 32 + 1)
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

/-- Coordinates `0..count-1` of the fused coefficient-row loop (`CoefRowCode`): each costs
the 10-instruction head, the shared core from its setup (`42 + 25·N`), and the 3-cycle tail. -/
def coefPrefixCost : Nat → Nat
  | 0 => 0
  | count + 1 => coefPrefixCost count + (55 + 25 * (coordinateUpdateBits true count / 32 + 1))

/-- The coefficient row of a column `j ≥ 1`: its 7-cycle prologue and the coordinates. -/
def coefRowCost (j : Nat) : Nat := if j = 0 then 0 else 7 + coefPrefixCost j

theorem coefPrefixCost_ge (j : Nat) (positive : j ≠ 0) : 55 ≤ coefPrefixCost j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive
  rw [coefPrefixCost]; omega

/-- After the pivot fold: decode `q` (1988..1993), jump to `APP` and append the pending term
`(-q, j)` (13 cycles). The basis row of `k` is updated lazily at the end of the sweep. -/
def reductionRowTailBudget (_column : Nat) : Nat := 20

/-- The fused pivot update `ν[k][j] -= q·d_index` run after a nonzero nearest quotient
(`PivotFoldRun.lean`): `29 + 16·L` cycles for a divisor of `L ≤ ⌊35·index/32⌋ + 1` limbs. -/
def pivotFoldBudget (index : Nat) : Nat := 29 + 16 * (35 * index / 32 + 1)

def reductionRowBudget (column : Nat) : Nat :=
  reductionRowTailBudget column + pivotFoldBudget (column + 1)

/-- The probe (words 2194..2209): slot addresses, both lengths, two zero words above the
coefficient, and the jump to the nearest-quotient block at 4641. -/
def reductionProbeBudget (_rank _index : Nat) : Nat := 16

/-- No separate preparation: the block reads `2a` and `d` directly. -/
def reductionQuotientPrepBudget (_rank _index : Nat) : Nat := 0

/-- Limbs of a source coefficient `ν[j][column]` (`|·| ≤ 2^(35·column+34)`). -/
def lazySourceLimbs (column : Nat) : Nat := (35 * column + 34) / 32 + 1

/-- Entering column `column` of the sweep: the first column (`column + 1 = rank`) through the
5-cycle `S0` stub, every later one through the lazy catch-up (`LazyRun.run_catchup`) of
`ν[rank][column]` against at most `rank - 1 - column` pending terms. -/
def lazyEntryBudget (rank column : Nat) : Nat :=
  if column + 1 = rank then 5
  else 57 + 17 * ((35 * column + 94) / 32) + (rank - 1 - column) * (16 + 11 * lazySourceLimbs column)

/-- The same entry when no term is pending (a no-op sweep). -/
def lazyNoopEntry (rank column : Nat) : Nat := if column + 1 = rank then 5 else 6

theorem lazyNoopEntry_le (rank column : Nat) : lazyNoopEntry rank column ≤ lazyEntryBudget rank column := by
  unfold lazyNoopEntry lazyEntryBudget; split <;> omega

def pricedLazyEntry (rank column : Nat) (skip : Bool) : Nat :=
  if skip then lazyNoopEntry rank column else lazyEntryBudget rank column

/-- The lazy basis flush (`LazyBasis.run_basisFlush`, from word 242): `42 + 60·R` cycles for
`R` pending terms. Each reducing column pays its term (`60`), the last column the fixed part. -/
def flushTermBudget : Nat := 60
def flushFixedBudget (column : Nat) : Nat := if column = 0 then 42 else 0
def flushNoopBudget (column : Nat) : Nat := if column = 0 then 5 else 0

/-- One column: entry, the column from 2194 to the tail at 288, the 3-cycle tail, and its share
of the basis flush. -/
def reductionColumnCycleBudget (rank column : Nat) : Nat :=
  reductionDivisionBudget rank (column + 1) + reductionRowBudget column +
    reductionQuotientPrepBudget rank (column+1) + reductionProbeBudget rank (column+1) + 3 +
    lazyEntryBudget rank column + flushTermBudget + flushFixedBudget column

def reductionSweepBudget (rank : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => reductionSweepBudget rank count + reductionColumnCycleBudget rank count

def reductionNoopBudget (rank : Nat) : Nat → Nat
  | 0 => 0
  | count+1 => reductionNoopBudget rank count +
      (reductionProbeBudget rank (count+1) + reductionDivisionBudget rank (count+1) + 3 +
        lazyNoopEntry rank count + flushNoopBudget count)

theorem reductionNoopBudget_le (rank count : Nat) :
    reductionNoopBudget rank count ≤ reductionSweepBudget rank count := by
  induction count with
  | zero => exact le_rfl
  | succ count earlier =>
    rw [reductionNoopBudget,reductionSweepBudget]
    unfold reductionColumnCycleBudget flushNoopBudget flushFixedBudget flushTermBudget
    have := lazyNoopEntry_le rank count
    split <;> omega

def pricedReductionColumn (rank column : Nat) (skip : Bool) : Nat :=
  if skip then reductionProbeBudget rank (column+1) + reductionDivisionBudget rank (column+1) + 3 +
    lazyNoopEntry rank column + flushNoopBudget column
  else reductionColumnCycleBudget rank column

def pricedReductionSweep (rank count : Nat) (skip : Bool) : Nat :=
  if skip then reductionNoopBudget rank count else reductionSweepBudget rank count

theorem pricedReductionSweep_succ (rank count : Nat) (skip : Bool) :
    pricedReductionSweep rank (count+1) skip =
      pricedReductionSweep rank count skip + pricedReductionColumn rank count skip := by
  cases skip <;> rfl

def reductionCredit (rank : Nat) : Nat :=
  reductionSweepBudget rank rank - reductionNoopBudget rank rank

/-- After a swap at `rank > 1` the machine enters the next iteration at the skip head
(image word 179) and does not run the descending sweep of row `rank-1` at all. -/
def guaranteedRetreatCredit (rank : Nat) : Nat :=
  if 1 < rank then reductionSweepBudget (rank-1) (rank-1) else 0

theorem reductionDividendBits_le {rank index : Nat} (hr : rank ≤ 7) (hi : index ≤ 8) :
    reductionDividendBits rank index ≤ 5506 := by
  unfold reductionDividendBits reductionCoefficientBits reductionPrefixBits reductionInitialBits reductionGrowthBits
  omega

end HermiteSVP.RiscvCandidate
