import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_20 : checkZubBinI zubCert_50 zubP_50 20 = true := by decide
theorem zubBin_ok_50_21 : checkZubBinI zubCert_50 zubP_50 21 = true := by decide
theorem zubBin_ok_50_22 : checkZubBinI zubCert_50 zubP_50 22 = true := by decide
theorem zubBin_ok_50_23 : checkZubBinI zubCert_50 zubP_50 23 = true := by decide
theorem zubBin_ok_50_24 : checkZubBinI zubCert_50 zubP_50 24 = true := by decide
theorem zubBin_ok_50_25 : checkZubBinI zubCert_50 zubP_50 25 = true := by decide
theorem zubBin_ok_50_26 : checkZubBinI zubCert_50 zubP_50 26 = true := by decide
theorem zubBin_ok_50_27 : checkZubBinI zubCert_50 zubP_50 27 = true := by decide
theorem zubBin_ok_50_28 : checkZubBinI zubCert_50 zubP_50 28 = true := by decide
theorem zubBin_ok_50_29 : checkZubBinI zubCert_50 zubP_50 29 = true := by decide

end HermiteSVP.Bkz.JointDZData50
