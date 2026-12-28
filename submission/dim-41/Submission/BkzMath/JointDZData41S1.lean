import Submission.BkzMath.JointDZData41Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData41
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_41_10 : checkZubBinI zubCert_41 zubP_41 10 = true := by decide
theorem zubBin_ok_41_11 : checkZubBinI zubCert_41 zubP_41 11 = true := by decide
theorem zubBin_ok_41_12 : checkZubBinI zubCert_41 zubP_41 12 = true := by decide
theorem zubBin_ok_41_13 : checkZubBinI zubCert_41 zubP_41 13 = true := by decide
theorem zubBin_ok_41_14 : checkZubBinI zubCert_41 zubP_41 14 = true := by decide
theorem zubBin_ok_41_15 : checkZubBinI zubCert_41 zubP_41 15 = true := by decide
theorem zubBin_ok_41_16 : checkZubBinI zubCert_41 zubP_41 16 = true := by decide
theorem zubBin_ok_41_17 : checkZubBinI zubCert_41 zubP_41 17 = true := by decide
theorem zubBin_ok_41_18 : checkZubBinI zubCert_41 zubP_41 18 = true := by decide
theorem zubBin_ok_41_19 : checkZubBinI zubCert_41 zubP_41 19 = true := by decide

end HermiteSVP.Bkz.JointDZData41
