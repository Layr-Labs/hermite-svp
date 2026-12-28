import Submission.BkzMath.JointDZData54Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData54
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_54_5 : checkZubBinI zubCert_54 zubP_54 5 = true := by decide
theorem zubBin_ok_54_6 : checkZubBinI zubCert_54 zubP_54 6 = true := by decide
theorem zubBin_ok_54_7 : checkZubBinI zubCert_54 zubP_54 7 = true := by decide
theorem zubBin_ok_54_8 : checkZubBinI zubCert_54 zubP_54 8 = true := by decide
theorem zubBin_ok_54_9 : checkZubBinI zubCert_54 zubP_54 9 = true := by decide

end HermiteSVP.Bkz.JointDZData54
