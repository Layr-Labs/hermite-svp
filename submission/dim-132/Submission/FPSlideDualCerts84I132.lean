import Submission.FPSlideDualCerts84I1
import Submission.FPSlideDualCerts84I2
import Submission.FPSlideDualCerts84I3
import Submission.FPSlideDualCerts84I4

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

namespace HermiteSVP.Gen.FPSlideDualCerts84I132
open HermiteSVP.Gen.FPSlideDualCut132 HermiteSVP.Gen.FPSlideDualCerts84I0

def sd132_84_131 : SecantBundle132 :=
  ⟨1, sd132_84_131_rb, (.split 119 477540973 (.split 83 481061173 (.split 106 459556902 HermiteSVP.Gen.FPSlideDualCerts84I1.sd132_84_131_shard1 HermiteSVP.Gen.FPSlideDualCerts84I2.sd132_84_131_shard2) HermiteSVP.Gen.FPSlideDualCerts84I3.sd132_84_131_shard3) HermiteSVP.Gen.FPSlideDualCerts84I4.sd132_84_131_shard4)⟩

theorem sd132_84_131_ok : checkSecantBundle132 131 84 131 6059441 809523 nodeCap84I132 sd132_84_131 = true := by
  simp only [checkSecantBundle132, checkSecantCutTree132, sd132_84_131, HermiteSVP.Gen.FPSlideDualCerts84I1.sd132_84_131_shard1_ok, HermiteSVP.Gen.FPSlideDualCerts84I2.sd132_84_131_shard2_ok, HermiteSVP.Gen.FPSlideDualCerts84I3.sd132_84_131_shard3_ok, HermiteSVP.Gen.FPSlideDualCerts84I4.sd132_84_131_shard4_ok]
  decide

end HermiteSVP.Gen.FPSlideDualCerts84I132
