import Submission.BkzMath.JointDZ64TightBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZ64Tight
open HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64t_70 : checkZubBinI zubCert_64t zubP_64t 70 = true := by decide
theorem zubBin_ok_64t_71 : checkZubBinI zubCert_64t zubP_64t 71 = true := by decide
theorem zubBin_ok_64t_72 : checkZubBinI zubCert_64t zubP_64t 72 = true := by decide
theorem zubBin_ok_64t_73 : checkZubBinI zubCert_64t zubP_64t 73 = true := by decide
theorem zubBin_ok_64t_74 : checkZubBinI zubCert_64t zubP_64t 74 = true := by decide

end HermiteSVP.Bkz.JointDZ64Tight
