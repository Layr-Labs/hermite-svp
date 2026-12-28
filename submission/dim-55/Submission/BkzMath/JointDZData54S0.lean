import Submission.BkzMath.JointDZData54Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData54
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_54_0 : checkZubBinI zubCert_54 zubP_54 0 = true := by decide
theorem zubBin_ok_54_1 : checkZubBinI zubCert_54 zubP_54 1 = true := by decide
theorem zubBin_ok_54_2 : checkZubBinI zubCert_54 zubP_54 2 = true := by decide
theorem zubBin_ok_54_3 : checkZubBinI zubCert_54 zubP_54 3 = true := by decide
theorem zubBin_ok_54_4 : checkZubBinI zubCert_54 zubP_54 4 = true := by decide

end HermiteSVP.Bkz.JointDZData54
