import Submission.BkzMath.JointDZData58Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData58
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_58_24 : checkZubBinI zubCert_58 zubP_58 24 = true := by decide
theorem zubBin_ok_58_25 : checkZubBinI zubCert_58 zubP_58 25 = true := by decide
theorem zubBin_ok_58_26 : checkZubBinI zubCert_58 zubP_58 26 = true := by decide
theorem zubBin_ok_58_27 : checkZubBinI zubCert_58 zubP_58 27 = true := by decide
theorem zubBin_ok_58_28 : checkZubBinI zubCert_58 zubP_58 28 = true := by decide
theorem zubBin_ok_58_29 : checkZubBinI zubCert_58 zubP_58 29 = true := by decide
theorem zubBin_ok_58_30 : checkZubBinI zubCert_58 zubP_58 30 = true := by decide

end HermiteSVP.Bkz.JointDZData58
