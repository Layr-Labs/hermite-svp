import Submission.BkzMath.JointDZData49Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData49
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_49_20 : checkZubBinI zubCert_49 zubP_49 20 = true := by decide
theorem zubBin_ok_49_21 : checkZubBinI zubCert_49 zubP_49 21 = true := by decide
theorem zubBin_ok_49_22 : checkZubBinI zubCert_49 zubP_49 22 = true := by decide
theorem zubBin_ok_49_23 : checkZubBinI zubCert_49 zubP_49 23 = true := by decide
theorem zubBin_ok_49_24 : checkZubBinI zubCert_49 zubP_49 24 = true := by decide

end HermiteSVP.Bkz.JointDZData49
