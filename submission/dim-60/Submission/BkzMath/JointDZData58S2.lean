import Submission.BkzMath.JointDZData58Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData58
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_58_16 : checkZubBinI zubCert_58 zubP_58 16 = true := by decide
theorem zubBin_ok_58_17 : checkZubBinI zubCert_58 zubP_58 17 = true := by decide
theorem zubBin_ok_58_18 : checkZubBinI zubCert_58 zubP_58 18 = true := by decide
theorem zubBin_ok_58_19 : checkZubBinI zubCert_58 zubP_58 19 = true := by decide
theorem zubBin_ok_58_20 : checkZubBinI zubCert_58 zubP_58 20 = true := by decide
theorem zubBin_ok_58_21 : checkZubBinI zubCert_58 zubP_58 21 = true := by decide
theorem zubBin_ok_58_22 : checkZubBinI zubCert_58 zubP_58 22 = true := by decide
theorem zubBin_ok_58_23 : checkZubBinI zubCert_58 zubP_58 23 = true := by decide

end HermiteSVP.Bkz.JointDZData58
