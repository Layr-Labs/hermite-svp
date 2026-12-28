import Submission.BkzMath.JointDZData53Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData53
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_53_5 : checkZubBinI zubCert_53 zubP_53 5 = true := by decide
theorem zubBin_ok_53_6 : checkZubBinI zubCert_53 zubP_53 6 = true := by decide
theorem zubBin_ok_53_7 : checkZubBinI zubCert_53 zubP_53 7 = true := by decide
theorem zubBin_ok_53_8 : checkZubBinI zubCert_53 zubP_53 8 = true := by decide
theorem zubBin_ok_53_9 : checkZubBinI zubCert_53 zubP_53 9 = true := by decide

end HermiteSVP.Bkz.JointDZData53
