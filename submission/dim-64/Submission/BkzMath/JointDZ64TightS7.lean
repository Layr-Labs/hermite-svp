import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_35 : checkZubBinI zubCert_64t zubP_64t 35 = true := by decide
theorem zubBin_ok_64t_36 : checkZubBinI zubCert_64t zubP_64t 36 = true := by decide
theorem zubBin_ok_64t_37 : checkZubBinI zubCert_64t zubP_64t 37 = true := by decide
theorem zubBin_ok_64t_38 : checkZubBinI zubCert_64t zubP_64t 38 = true := by decide
theorem zubBin_ok_64t_39 : checkZubBinI zubCert_64t zubP_64t 39 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
