import Submission.BkzMath.JointDZData49Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData49
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_49_45 : checkZubBinI zubCert_49 zubP_49 45 = true := by decide
theorem zubBin_ok_49_46 : checkZubBinI zubCert_49 zubP_49 46 = true := by decide
theorem zubBin_ok_49_47 : checkZubBinI zubCert_49 zubP_49 47 = true := by decide
theorem zubBin_ok_49_48 : checkZubBinI zubCert_49 zubP_49 48 = true := by decide
theorem zubBin_ok_49_49 : checkZubBinI zubCert_49 zubP_49 49 = true := by decide

end HermiteSVP.Bkz.JointDZData49
