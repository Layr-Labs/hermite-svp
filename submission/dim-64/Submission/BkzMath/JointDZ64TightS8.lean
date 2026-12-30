import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_40 : checkZubBinI zubCert_64t zubP_64t 40 = true := by decide
theorem zubBin_ok_64t_41 : checkZubBinI zubCert_64t zubP_64t 41 = true := by decide
theorem zubBin_ok_64t_42 : checkZubBinI zubCert_64t zubP_64t 42 = true := by decide
theorem zubBin_ok_64t_43 : checkZubBinI zubCert_64t zubP_64t 43 = true := by decide
theorem zubBin_ok_64t_44 : checkZubBinI zubCert_64t zubP_64t 44 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
