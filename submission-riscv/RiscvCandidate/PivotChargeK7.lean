import RiscvCandidate.PivotChargeDefs

/-! Total swap charge at index 7 over its largest contraction count. -/
namespace HermiteSVP.RiscvCandidate

theorem chargeSum_total_7 : chargeSum 7 (swapCountBound 7) ≤ 2794920 := by
  decide +kernel

end HermiteSVP.RiscvCandidate
