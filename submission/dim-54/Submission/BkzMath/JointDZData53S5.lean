import Submission.BkzMath.JointDZData53Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData53
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_53_25 : checkZubBinI zubCert_53 zubP_53 25 = true := by decide
theorem zubBin_ok_53_26 : checkZubBinI zubCert_53 zubP_53 26 = true := by decide
theorem zubBin_ok_53_27 : checkZubBinI zubCert_53 zubP_53 27 = true := by decide
theorem zubBin_ok_53_28 : checkZubBinI zubCert_53 zubP_53 28 = true := by decide
theorem zubBin_ok_53_29 : checkZubBinI zubCert_53 zubP_53 29 = true := by decide

end HermiteSVP.Bkz.JointDZData53
