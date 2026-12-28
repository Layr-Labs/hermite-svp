import Submission.BkzMath.JointDZData49Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData49
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_49_5 : checkZubBinI zubCert_49 zubP_49 5 = true := by decide
theorem zubBin_ok_49_6 : checkZubBinI zubCert_49 zubP_49 6 = true := by decide
theorem zubBin_ok_49_7 : checkZubBinI zubCert_49 zubP_49 7 = true := by decide
theorem zubBin_ok_49_8 : checkZubBinI zubCert_49 zubP_49 8 = true := by decide
theorem zubBin_ok_49_9 : checkZubBinI zubCert_49 zubP_49 9 = true := by decide

end HermiteSVP.Bkz.JointDZData49
