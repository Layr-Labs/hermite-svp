import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_20 : checkZubBinI zubCert_64t zubP_64t 20 = true := by decide
theorem zubBin_ok_64t_21 : checkZubBinI zubCert_64t zubP_64t 21 = true := by decide
theorem zubBin_ok_64t_22 : checkZubBinI zubCert_64t zubP_64t 22 = true := by decide
theorem zubBin_ok_64t_23 : checkZubBinI zubCert_64t zubP_64t 23 = true := by decide
theorem zubBin_ok_64t_24 : checkZubBinI zubCert_64t zubP_64t 24 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
