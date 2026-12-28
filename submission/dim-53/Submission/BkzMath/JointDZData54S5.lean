import Submission.BkzMath.JointDZData54Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData54
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_54_25 : checkZubBinI zubCert_54 zubP_54 25 = true := by decide
theorem zubBin_ok_54_26 : checkZubBinI zubCert_54 zubP_54 26 = true := by decide
theorem zubBin_ok_54_27 : checkZubBinI zubCert_54 zubP_54 27 = true := by decide
theorem zubBin_ok_54_28 : checkZubBinI zubCert_54 zubP_54 28 = true := by decide
theorem zubBin_ok_54_29 : checkZubBinI zubCert_54 zubP_54 29 = true := by decide

end HermiteSVP.Bkz.JointDZData54
