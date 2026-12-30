import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_5 : checkZubBinI zubCert_64t zubP_64t 5 = true := by decide
theorem zubBin_ok_64t_6 : checkZubBinI zubCert_64t zubP_64t 6 = true := by decide
theorem zubBin_ok_64t_7 : checkZubBinI zubCert_64t zubP_64t 7 = true := by decide
theorem zubBin_ok_64t_8 : checkZubBinI zubCert_64t zubP_64t 8 = true := by decide
theorem zubBin_ok_64t_9 : checkZubBinI zubCert_64t zubP_64t 9 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
