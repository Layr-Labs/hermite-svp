import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_10 : checkZubBinI zubCert_64t zubP_64t 10 = true := by decide
theorem zubBin_ok_64t_11 : checkZubBinI zubCert_64t zubP_64t 11 = true := by decide
theorem zubBin_ok_64t_12 : checkZubBinI zubCert_64t zubP_64t 12 = true := by decide
theorem zubBin_ok_64t_13 : checkZubBinI zubCert_64t zubP_64t 13 = true := by decide
theorem zubBin_ok_64t_14 : checkZubBinI zubCert_64t zubP_64t 14 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
