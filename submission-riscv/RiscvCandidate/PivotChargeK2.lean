import RiscvCandidate.PivotChargeDefs

/-! Total swap charge at index 2 over its largest contraction count. -/
namespace HermiteSVP.RiscvCandidate

theorem chargeSum_total_2 : chargeSum 2 (swapCountBound 2) ≤ 2358884 := by
  decide +kernel

end HermiteSVP.RiscvCandidate
