import Submission.BkzMath.JointDZData53Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData53
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_53_10 : checkZubBinI zubCert_53 zubP_53 10 = true := by decide
theorem zubBin_ok_53_11 : checkZubBinI zubCert_53 zubP_53 11 = true := by decide
theorem zubBin_ok_53_12 : checkZubBinI zubCert_53 zubP_53 12 = true := by decide
theorem zubBin_ok_53_13 : checkZubBinI zubCert_53 zubP_53 13 = true := by decide
theorem zubBin_ok_53_14 : checkZubBinI zubCert_53 zubP_53 14 = true := by decide

end HermiteSVP.Bkz.JointDZData53
