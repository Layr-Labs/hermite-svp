import RiscvCandidate.PivotChargeDefs

/-! Total swap charge at index 5 over its largest contraction count. -/
namespace HermiteSVP.RiscvCandidate

theorem chargeSum_total_5 : chargeSum 5 (swapCountBound 5) ≤ 2573656 := by
  decide +kernel

end HermiteSVP.RiscvCandidate
