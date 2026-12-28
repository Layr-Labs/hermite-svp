import Submission.BkzMath.JointDZData49Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData49
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_49_10 : checkZubBinI zubCert_49 zubP_49 10 = true := by decide
theorem zubBin_ok_49_11 : checkZubBinI zubCert_49 zubP_49 11 = true := by decide
theorem zubBin_ok_49_12 : checkZubBinI zubCert_49 zubP_49 12 = true := by decide
theorem zubBin_ok_49_13 : checkZubBinI zubCert_49 zubP_49 13 = true := by decide
theorem zubBin_ok_49_14 : checkZubBinI zubCert_49 zubP_49 14 = true := by decide

end HermiteSVP.Bkz.JointDZData49
