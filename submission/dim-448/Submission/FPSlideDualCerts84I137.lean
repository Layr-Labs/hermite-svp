import Submission.FPSlideDualCerts84I137Base
import Submission.FPSlideDualCerts84I137S0
import Submission.FPSlideDualCerts84I137S1
import Submission.FPSlideDualCerts84I137S2
import Submission.FPSlideDualCerts84I137S3
import Submission.FPSlideDualCerts84I137S4
import Submission.FPSlideDualCerts84I137S5
import Submission.FPSlideDualCerts84I137S6
import Submission.FPSlideDualCerts84I137S7
import Submission.FPSlideDualCerts84I137S8

set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 8000000

namespace HermiteSVP.Gen.FPSlideDualCerts84I137
open HermiteSVP.Gen.FPSlideDualCut137 HermiteSVP.Gen.FPSlideDualCerts84I137Base

def sd137_84_137 : SecantBundle132 := ⟨1, sd137_84_137_rb, (.split 108 468771743 (.split 127 462374430 (.split 83 481208652 (.split 135 499564588 (.split 96 473123811 HermiteSVP.Gen.FPSlideDualCerts84I137S0.sd137_84_137_shard0 HermiteSVP.Gen.FPSlideDualCerts84I137S1.sd137_84_137_shard1) HermiteSVP.Gen.FPSlideDualCerts84I137S2.sd137_84_137_shard2) HermiteSVP.Gen.FPSlideDualCerts84I137S3.sd137_84_137_shard3) HermiteSVP.Gen.FPSlideDualCerts84I137S4.sd137_84_137_shard4) (.split 83 485460884 (.split 131 467698045 (.split 96 466800680 HermiteSVP.Gen.FPSlideDualCerts84I137S5.sd137_84_137_shard5 HermiteSVP.Gen.FPSlideDualCerts84I137S6.sd137_84_137_shard6) HermiteSVP.Gen.FPSlideDualCerts84I137S7.sd137_84_137_shard7) HermiteSVP.Gen.FPSlideDualCerts84I137S8.sd137_84_137_shard8))⟩

theorem sd137_84_137_ok : checkSecantBundle132 137 84 136 6059441 136449 nodeCap84I137 sd137_84_137 = true := by
  have htree : checkSecantCutTree132 137 84 136 6059441 136449 nodeCap84I137 sd137_84_137_rb [] sd137_84_137.tree = true := by
    simp only [checkSecantCutTree132, sd137_84_137, HermiteSVP.Gen.FPSlideDualCerts84I137S0.sd137_84_137_shard0_ok, HermiteSVP.Gen.FPSlideDualCerts84I137S1.sd137_84_137_shard1_ok, HermiteSVP.Gen.FPSlideDualCerts84I137S2.sd137_84_137_shard2_ok, HermiteSVP.Gen.FPSlideDualCerts84I137S3.sd137_84_137_shard3_ok, HermiteSVP.Gen.FPSlideDualCerts84I137S4.sd137_84_137_shard4_ok, HermiteSVP.Gen.FPSlideDualCerts84I137S5.sd137_84_137_shard5_ok, HermiteSVP.Gen.FPSlideDualCerts84I137S6.sd137_84_137_shard6_ok, HermiteSVP.Gen.FPSlideDualCerts84I137S7.sd137_84_137_shard7_ok, HermiteSVP.Gen.FPSlideDualCerts84I137S8.sd137_84_137_shard8_ok]
    decide
  have hrb_ok : (Nat.ble 1 137 && Nat.ble 137 137 && Nat.blt 0 1 && Nat.beq sd137_84_137_rb.length (Nat.sub 137 1) && checkRootBoxList132 137 84 136 6059441 136449 1 sd137_84_137_rb) = true := by
    simpa only [Bool.decide_eq_true] using sd137_84_137_rb_ok
  have hd : sd137_84_137.dRootBox = 1 := rfl
  have hrb : sd137_84_137.rootBox = sd137_84_137_rb := rfl
  unfold checkSecantBundle132
  rw [hd, hrb, hrb_ok, htree]
  rfl

end HermiteSVP.Gen.FPSlideDualCerts84I137
