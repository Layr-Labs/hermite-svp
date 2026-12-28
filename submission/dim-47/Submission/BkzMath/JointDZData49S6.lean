import Submission.BkzMath.JointDZData49Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData49
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_49_30 : checkZubBinI zubCert_49 zubP_49 30 = true := by decide
theorem zubBin_ok_49_31 : checkZubBinI zubCert_49 zubP_49 31 = true := by decide
theorem zubBin_ok_49_32 : checkZubBinI zubCert_49 zubP_49 32 = true := by decide
theorem zubBin_ok_49_33 : checkZubBinI zubCert_49 zubP_49 33 = true := by decide
theorem zubBin_ok_49_34 : checkZubBinI zubCert_49 zubP_49 34 = true := by decide

end HermiteSVP.Bkz.JointDZData49
