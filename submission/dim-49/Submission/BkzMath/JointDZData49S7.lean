import Submission.BkzMath.JointDZData49Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData49
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_49_35 : checkZubBinI zubCert_49 zubP_49 35 = true := by decide
theorem zubBin_ok_49_36 : checkZubBinI zubCert_49 zubP_49 36 = true := by decide
theorem zubBin_ok_49_37 : checkZubBinI zubCert_49 zubP_49 37 = true := by decide
theorem zubBin_ok_49_38 : checkZubBinI zubCert_49 zubP_49 38 = true := by decide
theorem zubBin_ok_49_39 : checkZubBinI zubCert_49 zubP_49 39 = true := by decide

end HermiteSVP.Bkz.JointDZData49
