import Submission.BkzMath.JointDZData54Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData54
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_54_30 : checkZubBinI zubCert_54 zubP_54 30 = true := by decide
theorem zubBin_ok_54_31 : checkZubBinI zubCert_54 zubP_54 31 = true := by decide
theorem zubBin_ok_54_32 : checkZubBinI zubCert_54 zubP_54 32 = true := by decide
theorem zubBin_ok_54_33 : checkZubBinI zubCert_54 zubP_54 33 = true := by decide
theorem zubBin_ok_54_34 : checkZubBinI zubCert_54 zubP_54 34 = true := by decide

end HermiteSVP.Bkz.JointDZData54
