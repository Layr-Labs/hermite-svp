import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_60 : checkZubBinI zubCert_64t zubP_64t 60 = true := by decide
theorem zubBin_ok_64t_61 : checkZubBinI zubCert_64t zubP_64t 61 = true := by decide
theorem zubBin_ok_64t_62 : checkZubBinI zubCert_64t zubP_64t 62 = true := by decide
theorem zubBin_ok_64t_63 : checkZubBinI zubCert_64t zubP_64t 63 = true := by decide
theorem zubBin_ok_64t_64 : checkZubBinI zubCert_64t zubP_64t 64 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
