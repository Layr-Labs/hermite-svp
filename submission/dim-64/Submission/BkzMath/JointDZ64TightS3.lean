import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_15 : checkZubBinI zubCert_64t zubP_64t 15 = true := by decide
theorem zubBin_ok_64t_16 : checkZubBinI zubCert_64t zubP_64t 16 = true := by decide
theorem zubBin_ok_64t_17 : checkZubBinI zubCert_64t zubP_64t 17 = true := by decide
theorem zubBin_ok_64t_18 : checkZubBinI zubCert_64t zubP_64t 18 = true := by decide
theorem zubBin_ok_64t_19 : checkZubBinI zubCert_64t zubP_64t 19 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
