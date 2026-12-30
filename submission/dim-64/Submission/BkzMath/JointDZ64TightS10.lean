import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_50 : checkZubBinI zubCert_64t zubP_64t 50 = true := by decide
theorem zubBin_ok_64t_51 : checkZubBinI zubCert_64t zubP_64t 51 = true := by decide
theorem zubBin_ok_64t_52 : checkZubBinI zubCert_64t zubP_64t 52 = true := by decide
theorem zubBin_ok_64t_53 : checkZubBinI zubCert_64t zubP_64t 53 = true := by decide
theorem zubBin_ok_64t_54 : checkZubBinI zubCert_64t zubP_64t 54 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
