import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_0 : checkZubBinI zubCert_64t zubP_64t 0 = true := by decide
theorem zubBin_ok_64t_1 : checkZubBinI zubCert_64t zubP_64t 1 = true := by decide
theorem zubBin_ok_64t_2 : checkZubBinI zubCert_64t zubP_64t 2 = true := by decide
theorem zubBin_ok_64t_3 : checkZubBinI zubCert_64t zubP_64t 3 = true := by decide
theorem zubBin_ok_64t_4 : checkZubBinI zubCert_64t zubP_64t 4 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
