import Submission.BkzMath.JointDZData58Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData58
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_58_8 : checkZubBinI zubCert_58 zubP_58 8 = true := by decide
theorem zubBin_ok_58_9 : checkZubBinI zubCert_58 zubP_58 9 = true := by decide
theorem zubBin_ok_58_10 : checkZubBinI zubCert_58 zubP_58 10 = true := by decide
theorem zubBin_ok_58_11 : checkZubBinI zubCert_58 zubP_58 11 = true := by decide
theorem zubBin_ok_58_12 : checkZubBinI zubCert_58 zubP_58 12 = true := by decide
theorem zubBin_ok_58_13 : checkZubBinI zubCert_58 zubP_58 13 = true := by decide
theorem zubBin_ok_58_14 : checkZubBinI zubCert_58 zubP_58 14 = true := by decide
theorem zubBin_ok_58_15 : checkZubBinI zubCert_58 zubP_58 15 = true := by decide

end HermiteSVP.Bkz.JointDZData58
