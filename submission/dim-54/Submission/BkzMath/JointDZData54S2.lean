import Submission.BkzMath.JointDZData54Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData54
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_54_10 : checkZubBinI zubCert_54 zubP_54 10 = true := by decide
theorem zubBin_ok_54_11 : checkZubBinI zubCert_54 zubP_54 11 = true := by decide
theorem zubBin_ok_54_12 : checkZubBinI zubCert_54 zubP_54 12 = true := by decide
theorem zubBin_ok_54_13 : checkZubBinI zubCert_54 zubP_54 13 = true := by decide
theorem zubBin_ok_54_14 : checkZubBinI zubCert_54 zubP_54 14 = true := by decide

end HermiteSVP.Bkz.JointDZData54
