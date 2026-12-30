import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_25 : checkZubBinI zubCert_64t zubP_64t 25 = true := by decide
theorem zubBin_ok_64t_26 : checkZubBinI zubCert_64t zubP_64t 26 = true := by decide
theorem zubBin_ok_64t_27 : checkZubBinI zubCert_64t zubP_64t 27 = true := by decide
theorem zubBin_ok_64t_28 : checkZubBinI zubCert_64t zubP_64t 28 = true := by decide
theorem zubBin_ok_64t_29 : checkZubBinI zubCert_64t zubP_64t 29 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
