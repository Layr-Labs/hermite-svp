import Submission.BkzMath.JointDZData42Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData42
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_42_20 : checkZubBinI zubCert_42 zubP_42 20 = true := by decide
theorem zubBin_ok_42_21 : checkZubBinI zubCert_42 zubP_42 21 = true := by decide
theorem zubBin_ok_42_22 : checkZubBinI zubCert_42 zubP_42 22 = true := by decide
theorem zubBin_ok_42_23 : checkZubBinI zubCert_42 zubP_42 23 = true := by decide
theorem zubBin_ok_42_24 : checkZubBinI zubCert_42 zubP_42 24 = true := by decide
theorem zubBin_ok_42_25 : checkZubBinI zubCert_42 zubP_42 25 = true := by decide
theorem zubBin_ok_42_26 : checkZubBinI zubCert_42 zubP_42 26 = true := by decide
theorem zubBin_ok_42_27 : checkZubBinI zubCert_42 zubP_42 27 = true := by decide
theorem zubBin_ok_42_28 : checkZubBinI zubCert_42 zubP_42 28 = true := by decide
theorem zubBin_ok_42_29 : checkZubBinI zubCert_42 zubP_42 29 = true := by decide

end HermiteSVP.Bkz.JointDZData42
