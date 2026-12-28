import Submission.BkzMath.JointDZData41Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData41
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_41_0 : checkZubBinI zubCert_41 zubP_41 0 = true := by decide
theorem zubBin_ok_41_1 : checkZubBinI zubCert_41 zubP_41 1 = true := by decide
theorem zubBin_ok_41_2 : checkZubBinI zubCert_41 zubP_41 2 = true := by decide
theorem zubBin_ok_41_3 : checkZubBinI zubCert_41 zubP_41 3 = true := by decide
theorem zubBin_ok_41_4 : checkZubBinI zubCert_41 zubP_41 4 = true := by decide
theorem zubBin_ok_41_5 : checkZubBinI zubCert_41 zubP_41 5 = true := by decide
theorem zubBin_ok_41_6 : checkZubBinI zubCert_41 zubP_41 6 = true := by decide
theorem zubBin_ok_41_7 : checkZubBinI zubCert_41 zubP_41 7 = true := by decide
theorem zubBin_ok_41_8 : checkZubBinI zubCert_41 zubP_41 8 = true := by decide
theorem zubBin_ok_41_9 : checkZubBinI zubCert_41 zubP_41 9 = true := by decide

end HermiteSVP.Bkz.JointDZData41
