import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_30 : checkZubBinI zubCert_64t zubP_64t 30 = true := by decide
theorem zubBin_ok_64t_31 : checkZubBinI zubCert_64t zubP_64t 31 = true := by decide
theorem zubBin_ok_64t_32 : checkZubBinI zubCert_64t zubP_64t 32 = true := by decide
theorem zubBin_ok_64t_33 : checkZubBinI zubCert_64t zubP_64t 33 = true := by decide
theorem zubBin_ok_64t_34 : checkZubBinI zubCert_64t zubP_64t 34 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
