import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_80 : checkZubBinI zubCert_64t zubP_64t 80 = true := by decide
theorem zubBin_ok_64t_81 : checkZubBinI zubCert_64t zubP_64t 81 = true := by decide
theorem zubBin_ok_64t_82 : checkZubBinI zubCert_64t zubP_64t 82 = true := by decide
theorem zubBin_ok_64t_83 : checkZubBinI zubCert_64t zubP_64t 83 = true := by decide
theorem zubBin_ok_64t_84 : checkZubBinI zubCert_64t zubP_64t 84 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
