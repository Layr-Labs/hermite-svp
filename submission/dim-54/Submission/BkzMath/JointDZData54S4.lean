import Submission.BkzMath.JointDZData54Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData54
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_54_20 : checkZubBinI zubCert_54 zubP_54 20 = true := by decide
theorem zubBin_ok_54_21 : checkZubBinI zubCert_54 zubP_54 21 = true := by decide
theorem zubBin_ok_54_22 : checkZubBinI zubCert_54 zubP_54 22 = true := by decide
theorem zubBin_ok_54_23 : checkZubBinI zubCert_54 zubP_54 23 = true := by decide
theorem zubBin_ok_54_24 : checkZubBinI zubCert_54 zubP_54 24 = true := by decide

end HermiteSVP.Bkz.JointDZData54
