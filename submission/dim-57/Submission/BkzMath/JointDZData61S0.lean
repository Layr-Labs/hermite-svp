import Submission.BkzMath.JointDZData61Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData61
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_61_0 : checkZubBinI zubCert_61 zubP_61 0 = true := by decide
theorem zubBin_ok_61_1 : checkZubBinI zubCert_61 zubP_61 1 = true := by decide
theorem zubBin_ok_61_2 : checkZubBinI zubCert_61 zubP_61 2 = true := by decide
theorem zubBin_ok_61_3 : checkZubBinI zubCert_61 zubP_61 3 = true := by decide
theorem zubBin_ok_61_4 : checkZubBinI zubCert_61 zubP_61 4 = true := by decide

end HermiteSVP.Bkz.JointDZData61
