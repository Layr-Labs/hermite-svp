import RiscvCandidate.LoopCycleBounds
import RiscvCandidate.SwapCycles

/-!
Definitions of the per-index swap charge used by the pivot potential, split out so the
per-index charge totals (`PivotChargeK1` .. `PivotChargeK7`) are checked in parallel.
-/
namespace HermiteSVP.RiscvCandidate

set_option maxRecDepth 10000

/-- The smallest positive integer that can be the starting determinant
of a chain of the given number of contractions by p_k/96 at index `k`. -/
def minimumSwapDeterminant (k : Nat) : Nat → Nat
  | 0 => 1
  | s+1 => (96 * minimumSwapDeterminant k s + lovaszNumerator k - 1) / lovaszNumerator k

/-- Largest number of contractions at index `k` from a Hadamard-bounded determinant. -/
def swapCountBound (k : Nat) : Nat :=
  if k ≤ 1 then 292 else if k = 2 then 385 else if k = 3 then 392 else if k = 4 then 334
  else if k = 5 then 321 else if k = 6 then 343 else 236

def swapAllowanceAt (k denBits : Nat) : Nat :=
  (reductionSweepBudget k k + lovaszSwapBudget k denBits + swapContinuationBudget 8 k denBits +
    (advancePrefixCost k - advancePrefixCost (max (k - 1) 1))) - guaranteedRetreatCredit k

def thresholdBits (k swaps : Nat) : Nat :=
  min (gramDetBits k) ((minimumSwapDeterminant k swaps - 1).log2 + 1)

def chargeSum (k count : Nat) : Nat :=
  ∑ i ∈ Finset.range count, swapAllowanceAt k (thresholdBits k (i+2))

end HermiteSVP.RiscvCandidate
