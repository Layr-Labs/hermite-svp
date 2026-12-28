import Submission.BkzMath.JointDZData49Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData49
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_49_0 : checkZubBinI zubCert_49 zubP_49 0 = true := by decide
theorem zubBin_ok_49_1 : checkZubBinI zubCert_49 zubP_49 1 = true := by decide
theorem zubBin_ok_49_2 : checkZubBinI zubCert_49 zubP_49 2 = true := by decide
theorem zubBin_ok_49_3 : checkZubBinI zubCert_49 zubP_49 3 = true := by decide
theorem zubBin_ok_49_4 : checkZubBinI zubCert_49 zubP_49 4 = true := by decide

end HermiteSVP.Bkz.JointDZData49
