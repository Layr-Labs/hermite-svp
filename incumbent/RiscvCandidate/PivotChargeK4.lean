import RiscvCandidate.PivotChargeDefs

/-! Total swap charge at index 4 over its largest contraction count. -/
namespace HermiteSVP.RiscvCandidate

theorem chargeSum_total_4 : chargeSum 4 (swapCountBound 4) ≤ 2306719 := by
  decide +kernel

end HermiteSVP.RiscvCandidate
