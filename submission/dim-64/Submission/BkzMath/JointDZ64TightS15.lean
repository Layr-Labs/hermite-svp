import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_75 : checkZubBinI zubCert_64t zubP_64t 75 = true := by decide
theorem zubBin_ok_64t_76 : checkZubBinI zubCert_64t zubP_64t 76 = true := by decide
theorem zubBin_ok_64t_77 : checkZubBinI zubCert_64t zubP_64t 77 = true := by decide
theorem zubBin_ok_64t_78 : checkZubBinI zubCert_64t zubP_64t 78 = true := by decide
theorem zubBin_ok_64t_79 : checkZubBinI zubCert_64t zubP_64t 79 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
