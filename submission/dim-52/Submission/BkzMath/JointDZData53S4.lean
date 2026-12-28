import Submission.BkzMath.JointDZData53Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData53
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_53_20 : checkZubBinI zubCert_53 zubP_53 20 = true := by decide
theorem zubBin_ok_53_21 : checkZubBinI zubCert_53 zubP_53 21 = true := by decide
theorem zubBin_ok_53_22 : checkZubBinI zubCert_53 zubP_53 22 = true := by decide
theorem zubBin_ok_53_23 : checkZubBinI zubCert_53 zubP_53 23 = true := by decide
theorem zubBin_ok_53_24 : checkZubBinI zubCert_53 zubP_53 24 = true := by decide

end HermiteSVP.Bkz.JointDZData53
