import Submission.BkzMath.JointDZData58Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData58
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_58_0 : checkZubBinI zubCert_58 zubP_58 0 = true := by decide
theorem zubBin_ok_58_1 : checkZubBinI zubCert_58 zubP_58 1 = true := by decide
theorem zubBin_ok_58_2 : checkZubBinI zubCert_58 zubP_58 2 = true := by decide
theorem zubBin_ok_58_3 : checkZubBinI zubCert_58 zubP_58 3 = true := by decide
theorem zubBin_ok_58_4 : checkZubBinI zubCert_58 zubP_58 4 = true := by decide
theorem zubBin_ok_58_5 : checkZubBinI zubCert_58 zubP_58 5 = true := by decide
theorem zubBin_ok_58_6 : checkZubBinI zubCert_58 zubP_58 6 = true := by decide
theorem zubBin_ok_58_7 : checkZubBinI zubCert_58 zubP_58 7 = true := by decide

end HermiteSVP.Bkz.JointDZData58
