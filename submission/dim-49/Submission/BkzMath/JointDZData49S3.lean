import Submission.BkzMath.JointDZData49Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData49
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_49_15 : checkZubBinI zubCert_49 zubP_49 15 = true := by decide
theorem zubBin_ok_49_16 : checkZubBinI zubCert_49 zubP_49 16 = true := by decide
theorem zubBin_ok_49_17 : checkZubBinI zubCert_49 zubP_49 17 = true := by decide
theorem zubBin_ok_49_18 : checkZubBinI zubCert_49 zubP_49 18 = true := by decide
theorem zubBin_ok_49_19 : checkZubBinI zubCert_49 zubP_49 19 = true := by decide

end HermiteSVP.Bkz.JointDZData49
