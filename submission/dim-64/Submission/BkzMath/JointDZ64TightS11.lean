import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_55 : checkZubBinI zubCert_64t zubP_64t 55 = true := by decide
theorem zubBin_ok_64t_56 : checkZubBinI zubCert_64t zubP_64t 56 = true := by decide
theorem zubBin_ok_64t_57 : checkZubBinI zubCert_64t zubP_64t 57 = true := by decide
theorem zubBin_ok_64t_58 : checkZubBinI zubCert_64t zubP_64t 58 = true := by decide
theorem zubBin_ok_64t_59 : checkZubBinI zubCert_64t zubP_64t 59 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
