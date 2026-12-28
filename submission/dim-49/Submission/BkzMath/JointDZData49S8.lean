import Submission.BkzMath.JointDZData49Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData49
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_49_40 : checkZubBinI zubCert_49 zubP_49 40 = true := by decide
theorem zubBin_ok_49_41 : checkZubBinI zubCert_49 zubP_49 41 = true := by decide
theorem zubBin_ok_49_42 : checkZubBinI zubCert_49 zubP_49 42 = true := by decide
theorem zubBin_ok_49_43 : checkZubBinI zubCert_49 zubP_49 43 = true := by decide
theorem zubBin_ok_49_44 : checkZubBinI zubCert_49 zubP_49 44 = true := by decide

end HermiteSVP.Bkz.JointDZData49
