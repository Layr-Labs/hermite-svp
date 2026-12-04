import RiscvCandidate.PivotChargeDefs

/-! Total swap charge at index 3 over its largest contraction count. -/
namespace HermiteSVP.RiscvCandidate

theorem chargeSum_total_3 : chargeSum 3 (swapCountBound 3) ≤ 2362829 := by
  decide +kernel

end HermiteSVP.RiscvCandidate
