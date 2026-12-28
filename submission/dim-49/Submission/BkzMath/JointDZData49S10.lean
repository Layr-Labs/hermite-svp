import Submission.BkzMath.JointDZData49Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData49
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_49_50 : checkZubBinI zubCert_49 zubP_49 50 = true := by decide
theorem zubBin_ok_49_51 : checkZubBinI zubCert_49 zubP_49 51 = true := by decide
theorem zubBin_ok_49_52 : checkZubBinI zubCert_49 zubP_49 52 = true := by decide
theorem zubBin_ok_49_53 : checkZubBinI zubCert_49 zubP_49 53 = true := by decide
theorem zubBin_ok_49_54 : checkZubBinI zubCert_49 zubP_49 54 = true := by decide

end HermiteSVP.Bkz.JointDZData49
