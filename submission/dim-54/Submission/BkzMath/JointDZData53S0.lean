import Submission.BkzMath.JointDZData53Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData53
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_53_0 : checkZubBinI zubCert_53 zubP_53 0 = true := by decide
theorem zubBin_ok_53_1 : checkZubBinI zubCert_53 zubP_53 1 = true := by decide
theorem zubBin_ok_53_2 : checkZubBinI zubCert_53 zubP_53 2 = true := by decide
theorem zubBin_ok_53_3 : checkZubBinI zubCert_53 zubP_53 3 = true := by decide
theorem zubBin_ok_53_4 : checkZubBinI zubCert_53 zubP_53 4 = true := by decide

end HermiteSVP.Bkz.JointDZData53
