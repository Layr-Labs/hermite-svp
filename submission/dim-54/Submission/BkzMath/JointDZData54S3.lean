import Submission.BkzMath.JointDZData54Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData54
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_54_15 : checkZubBinI zubCert_54 zubP_54 15 = true := by decide
theorem zubBin_ok_54_16 : checkZubBinI zubCert_54 zubP_54 16 = true := by decide
theorem zubBin_ok_54_17 : checkZubBinI zubCert_54 zubP_54 17 = true := by decide
theorem zubBin_ok_54_18 : checkZubBinI zubCert_54 zubP_54 18 = true := by decide
theorem zubBin_ok_54_19 : checkZubBinI zubCert_54 zubP_54 19 = true := by decide

end HermiteSVP.Bkz.JointDZData54
