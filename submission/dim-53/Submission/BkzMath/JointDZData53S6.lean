import Submission.BkzMath.JointDZData53Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData53
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_53_30 : checkZubBinI zubCert_53 zubP_53 30 = true := by decide
theorem zubBin_ok_53_31 : checkZubBinI zubCert_53 zubP_53 31 = true := by decide
theorem zubBin_ok_53_32 : checkZubBinI zubCert_53 zubP_53 32 = true := by decide
theorem zubBin_ok_53_33 : checkZubBinI zubCert_53 zubP_53 33 = true := by decide
theorem zubBin_ok_53_34 : checkZubBinI zubCert_53 zubP_53 34 = true := by decide

end HermiteSVP.Bkz.JointDZData53
