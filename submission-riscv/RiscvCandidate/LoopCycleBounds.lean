import RiscvCandidate.LLLLoopBound

/-! Summing the cycle allowances of advances at the successive outer indices. -/
namespace HermiteSVP.RiscvCandidate

/-- Sum of the upper cycle costs of the advancing transitions from index one
up to the specified index. -/
def advancePrefixCost : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => advancePrefixCost (k + 1) + (681003 * (k + 1) + 17379)

theorem advancePrefixCost_succ (k : Nat) (positive : 0 < k) :
    advancePrefixCost (k + 1) = advancePrefixCost k + (681003 * k + 17379) := by
  cases k with
  | zero => omega
  | succ k => rfl

theorem advancePrefixCost_le {n : Nat} (dim : n ≤ 8) : advancePrefixCost n ≤ 19189737 := by
  interval_cases n <;> decide

end HermiteSVP.RiscvCandidate
