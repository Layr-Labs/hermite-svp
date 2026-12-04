import RiscvCandidate.PivotChargeDefs

/-! Total swap charge at index 6 over its largest contraction count. -/
namespace HermiteSVP.RiscvCandidate

theorem chargeSum_total_6 : chargeSum 6 (swapCountBound 6) ≤ 2875868 := by
  decide +kernel

end HermiteSVP.RiscvCandidate
