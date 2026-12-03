import RiscvCandidate.PivotChargeDefs

/-! Total swap charge at index 1 over its largest contraction count. -/
namespace HermiteSVP.RiscvCandidate

theorem chargeSum_total_1 : chargeSum 1 (swapCountBound 1) ≤ 1382255 := by
  decide +kernel

end HermiteSVP.RiscvCandidate
