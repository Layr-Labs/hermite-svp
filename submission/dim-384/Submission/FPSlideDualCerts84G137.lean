import Submission.FPSlideDualCerts84G137Base
import Submission.FPSlideDualCerts84G137S0
import Submission.FPSlideDualCerts84G137S1

set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 8000000

namespace HermiteSVP.Gen.FPSlideDualCerts84G137
open HermiteSVP.Gen.FPSlideDualCut137 HermiteSVP.Gen.FPSlideDualCerts84G137Base

def sd137_84_135 : SecantBundle132 := ⟨1, sd137_84_135_rb, (.split 108 467569934 HermiteSVP.Gen.FPSlideDualCerts84G137S0.sd137_84_135_shard0 HermiteSVP.Gen.FPSlideDualCerts84G137S1.sd137_84_135_shard1)⟩

theorem sd137_84_135_ok : checkSecantBundle132 135 84 136 6059441 136449 nodeCap84G137 sd137_84_135 = true := by
  have htree : checkSecantCutTree132 135 84 136 6059441 136449 nodeCap84G137 sd137_84_135_rb [] sd137_84_135.tree = true := by
    simp only [checkSecantCutTree132, sd137_84_135, HermiteSVP.Gen.FPSlideDualCerts84G137S0.sd137_84_135_shard0_ok, HermiteSVP.Gen.FPSlideDualCerts84G137S1.sd137_84_135_shard1_ok]
    decide
  have hrb_ok : (Nat.ble 1 135 && Nat.ble 135 137 && Nat.blt 0 1 && Nat.beq sd137_84_135_rb.length (Nat.sub 135 1) && checkRootBoxList132 135 84 136 6059441 136449 1 sd137_84_135_rb) = true := by
    simpa only [Bool.decide_eq_true] using sd137_84_135_rb_ok
  have hd : sd137_84_135.dRootBox = 1 := rfl
  have hrb : sd137_84_135.rootBox = sd137_84_135_rb := rfl
  unfold checkSecantBundle132
  rw [hd, hrb, hrb_ok, htree]
  rfl

end HermiteSVP.Gen.FPSlideDualCerts84G137
