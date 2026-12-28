import Submission.BkzMath.JointDZData41Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData41
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_41_20 : checkZubBinI zubCert_41 zubP_41 20 = true := by decide
theorem zubBin_ok_41_21 : checkZubBinI zubCert_41 zubP_41 21 = true := by decide
theorem zubBin_ok_41_22 : checkZubBinI zubCert_41 zubP_41 22 = true := by decide
theorem zubBin_ok_41_23 : checkZubBinI zubCert_41 zubP_41 23 = true := by decide
theorem zubBin_ok_41_24 : checkZubBinI zubCert_41 zubP_41 24 = true := by decide
theorem zubBin_ok_41_25 : checkZubBinI zubCert_41 zubP_41 25 = true := by decide
theorem zubBin_ok_41_26 : checkZubBinI zubCert_41 zubP_41 26 = true := by decide
theorem zubBin_ok_41_27 : checkZubBinI zubCert_41 zubP_41 27 = true := by decide
theorem zubBin_ok_41_28 : checkZubBinI zubCert_41 zubP_41 28 = true := by decide

end HermiteSVP.Bkz.JointDZData41
