import Submission.FPSlideDualCerts84J1
import Submission.FPSlideDualCerts84J2
import Submission.FPSlideDualCerts84J3
import Submission.FPSlideDualCerts84J4
import Submission.FPSlideDualCerts84J5
import Submission.FPSlideDualCerts84J6

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

namespace HermiteSVP.Gen.FPSlideDualCerts84J132
open HermiteSVP.Gen.FPSlideDualCut132 HermiteSVP.Gen.FPSlideDualCerts84J0

def sd132_84_132 : SecantBundle132 :=
  ⟨1, sd132_84_132_rb, (.split 120 477060837 (.split 83 481235820 (.split 106 460306499 (.split 126 453485968 HermiteSVP.Gen.FPSlideDualCerts84J1.sd132_84_132_shard1 HermiteSVP.Gen.FPSlideDualCerts84J2.sd132_84_132_shard2) (.split 126 449008659 HermiteSVP.Gen.FPSlideDualCerts84J3.sd132_84_132_shard3 HermiteSVP.Gen.FPSlideDualCerts84J4.sd132_84_132_shard4)) HermiteSVP.Gen.FPSlideDualCerts84J5.sd132_84_132_shard5) HermiteSVP.Gen.FPSlideDualCerts84J6.sd132_84_132_shard6)⟩

theorem sd132_84_132_ok : checkSecantBundle132 132 84 131 6059441 809523 nodeCap84J132 sd132_84_132 = true := by
  simp only [checkSecantBundle132, checkSecantCutTree132, sd132_84_132, HermiteSVP.Gen.FPSlideDualCerts84J1.sd132_84_132_shard1_ok, HermiteSVP.Gen.FPSlideDualCerts84J2.sd132_84_132_shard2_ok, HermiteSVP.Gen.FPSlideDualCerts84J3.sd132_84_132_shard3_ok, HermiteSVP.Gen.FPSlideDualCerts84J4.sd132_84_132_shard4_ok, HermiteSVP.Gen.FPSlideDualCerts84J5.sd132_84_132_shard5_ok, HermiteSVP.Gen.FPSlideDualCerts84J6.sd132_84_132_shard6_ok]
  decide

end HermiteSVP.Gen.FPSlideDualCerts84J132
