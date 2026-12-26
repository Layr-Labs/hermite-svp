import Submission.FPSlideDualCerts84H137Base
import Submission.FPSlideDualCerts84H137S0
import Submission.FPSlideDualCerts84H137S1
import Submission.FPSlideDualCerts84H137S2
import Submission.FPSlideDualCerts84H137S3
import Submission.FPSlideDualCerts84H137S4
import Submission.FPSlideDualCerts84H137S5

set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 8000000

namespace HermiteSVP.Gen.FPSlideDualCerts84H137
open HermiteSVP.Gen.FPSlideDualCut137 HermiteSVP.Gen.FPSlideDualCerts84H137Base

def sd137_84_136 : SecantBundle132 := ⟨1, sd137_84_136_rb, (.split 108 468293718 (.split 126 462907081 (.split 83 480788556 HermiteSVP.Gen.FPSlideDualCerts84H137S0.sd137_84_136_shard0 HermiteSVP.Gen.FPSlideDualCerts84H137S1.sd137_84_136_shard1) HermiteSVP.Gen.FPSlideDualCerts84H137S2.sd137_84_136_shard2) (.split 83 484982860 (.split 130 468326130 HermiteSVP.Gen.FPSlideDualCerts84H137S3.sd137_84_136_shard3 HermiteSVP.Gen.FPSlideDualCerts84H137S4.sd137_84_136_shard4) HermiteSVP.Gen.FPSlideDualCerts84H137S5.sd137_84_136_shard5))⟩

theorem sd137_84_136_ok : checkSecantBundle132 136 84 136 6059441 136449 nodeCap84H137 sd137_84_136 = true := by
  have htree : checkSecantCutTree132 136 84 136 6059441 136449 nodeCap84H137 sd137_84_136_rb [] sd137_84_136.tree = true := by
    simp only [checkSecantCutTree132, sd137_84_136, HermiteSVP.Gen.FPSlideDualCerts84H137S0.sd137_84_136_shard0_ok, HermiteSVP.Gen.FPSlideDualCerts84H137S1.sd137_84_136_shard1_ok, HermiteSVP.Gen.FPSlideDualCerts84H137S2.sd137_84_136_shard2_ok, HermiteSVP.Gen.FPSlideDualCerts84H137S3.sd137_84_136_shard3_ok, HermiteSVP.Gen.FPSlideDualCerts84H137S4.sd137_84_136_shard4_ok, HermiteSVP.Gen.FPSlideDualCerts84H137S5.sd137_84_136_shard5_ok]
    decide
  have hrb_ok : (Nat.ble 1 136 && Nat.ble 136 137 && Nat.blt 0 1 && Nat.beq sd137_84_136_rb.length (Nat.sub 136 1) && checkRootBoxList132 136 84 136 6059441 136449 1 sd137_84_136_rb) = true := by
    simpa only [Bool.decide_eq_true] using sd137_84_136_rb_ok
  have hd : sd137_84_136.dRootBox = 1 := rfl
  have hrb : sd137_84_136.rootBox = sd137_84_136_rb := rfl
  unfold checkSecantBundle132
  rw [hd, hrb, hrb_ok, htree]
  rfl

end HermiteSVP.Gen.FPSlideDualCerts84H137
