import Submission.BkzMath.JointDZData53Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData53
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_53_35 : checkZubBinI zubCert_53 zubP_53 35 = true := by decide
theorem zubBin_ok_53_36 : checkZubBinI zubCert_53 zubP_53 36 = true := by decide
theorem zubBin_ok_53_37 : checkZubBinI zubCert_53 zubP_53 37 = true := by decide

end HermiteSVP.Bkz.JointDZData53
