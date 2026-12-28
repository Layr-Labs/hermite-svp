import Submission.BkzMath.JointDZData49Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData49
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_49_25 : checkZubBinI zubCert_49 zubP_49 25 = true := by decide
theorem zubBin_ok_49_26 : checkZubBinI zubCert_49 zubP_49 26 = true := by decide
theorem zubBin_ok_49_27 : checkZubBinI zubCert_49 zubP_49 27 = true := by decide
theorem zubBin_ok_49_28 : checkZubBinI zubCert_49 zubP_49 28 = true := by decide
theorem zubBin_ok_49_29 : checkZubBinI zubCert_49 zubP_49 29 = true := by decide

end HermiteSVP.Bkz.JointDZData49
