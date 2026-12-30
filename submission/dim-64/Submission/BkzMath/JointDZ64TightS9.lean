import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_45 : checkZubBinI zubCert_64t zubP_64t 45 = true := by decide
theorem zubBin_ok_64t_46 : checkZubBinI zubCert_64t zubP_64t 46 = true := by decide
theorem zubBin_ok_64t_47 : checkZubBinI zubCert_64t zubP_64t 47 = true := by decide
theorem zubBin_ok_64t_48 : checkZubBinI zubCert_64t zubP_64t 48 = true := by decide
theorem zubBin_ok_64t_49 : checkZubBinI zubCert_64t zubP_64t 49 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
