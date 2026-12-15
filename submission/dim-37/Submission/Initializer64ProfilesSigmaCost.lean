import Submission.Initializer64ProfilesCost
import Submission.CellProfileChain64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.Initializer64Profiles
open TargetBudget (determinantDigits sigmaDigits)

theorem determinantDigits_bound (k : Nat) (small : k ≤ 64) : determinantDigits k ≤ 141 := by
  unfold determinantDigits TargetBudget.digits
  omega
theorem sigmaDigits_bound (p : Nat) (small : p ≤ 62) : sigmaDigits p ≤ 4415 := by
  have product := Nat.mul_le_mul (show p+1 ≤ 63 by omega) (show p+2 ≤ 64 by omega)
  unfold sigmaDigits TargetBudget.digits TargetSchurBounds.sigmaExponent
  omega

theorem sigmaStep_widths (i j p : Nat) (small : p ≤ 62) (call : CellPlan64.Call) (widths : CellProfileCost64.Widths)
    (member : (call,widths)∈lift (sigmaStep i j p)) : widths.left ≤ 4556 ∧ widths.right ≤ 4556 := by
  have previous := sigmaDigits_bound (p-1) (by omega)
  have current := sigmaDigits_bound p small
  have diagonal := determinantDigits_bound (p+1) (by omega)
  have divisor := determinantDigits_bound p (by omega)
  simp only [lift,sigmaStep,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with same|same|same|same <;> cases same <;> simp only <;> omega

theorem sigmaStep_cost (i j p : Nat) (small : p ≤ 62) :
    CellProfileCost64.cost (lift (sigmaStep i j p)) ≤ sigmaCore p+4*159687 := by
  have envelope := CellProfileCost64.cost_envelope (lift (sigmaStep i j p)) 4556
    (sigmaStep_widths i j p small)
  have main : CellProfileCost64.coreCost (lift (sigmaStep i j p))=sigmaCore p := sigmaStep_core i j p
  have extras : CellProfileCost64.extraCost (lift (sigmaStep i j p)) 4556 ≤ 4*159687 := by
    simp only [CellProfileCost64.extraCost,lift,sigmaStep,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      CellPlan64.liftCall,CellProfileCost64.extra]
    decide
  rw [main] at envelope
  omega

end HermiteSVP.Lll.Initializer64Profiles
