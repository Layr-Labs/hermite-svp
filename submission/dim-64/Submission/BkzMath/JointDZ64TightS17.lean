import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_85 : checkZubBinI zubCert_64t zubP_64t 85 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
