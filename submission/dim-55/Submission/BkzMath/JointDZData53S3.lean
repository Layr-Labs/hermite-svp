import Submission.BkzMath.JointDZData53Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData53
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_53_15 : checkZubBinI zubCert_53 zubP_53 15 = true := by decide
theorem zubBin_ok_53_16 : checkZubBinI zubCert_53 zubP_53 16 = true := by decide
theorem zubBin_ok_53_17 : checkZubBinI zubCert_53 zubP_53 17 = true := by decide
theorem zubBin_ok_53_18 : checkZubBinI zubCert_53 zubP_53 18 = true := by decide
theorem zubBin_ok_53_19 : checkZubBinI zubCert_53 zubP_53 19 = true := by decide

end HermiteSVP.Bkz.JointDZData53
