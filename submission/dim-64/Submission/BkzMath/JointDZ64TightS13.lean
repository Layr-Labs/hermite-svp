import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_65 : checkZubBinI zubCert_64t zubP_64t 65 = true := by decide
theorem zubBin_ok_64t_66 : checkZubBinI zubCert_64t zubP_64t 66 = true := by decide
theorem zubBin_ok_64t_67 : checkZubBinI zubCert_64t zubP_64t 67 = true := by decide
theorem zubBin_ok_64t_68 : checkZubBinI zubCert_64t zubP_64t 68 = true := by decide
theorem zubBin_ok_64t_69 : checkZubBinI zubCert_64t zubP_64t 69 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
