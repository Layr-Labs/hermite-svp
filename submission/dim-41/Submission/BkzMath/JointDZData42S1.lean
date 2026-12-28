import Submission.BkzMath.JointDZData42Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData42
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_42_10 : checkZubBinI zubCert_42 zubP_42 10 = true := by decide
theorem zubBin_ok_42_11 : checkZubBinI zubCert_42 zubP_42 11 = true := by decide
theorem zubBin_ok_42_12 : checkZubBinI zubCert_42 zubP_42 12 = true := by decide
theorem zubBin_ok_42_13 : checkZubBinI zubCert_42 zubP_42 13 = true := by decide
theorem zubBin_ok_42_14 : checkZubBinI zubCert_42 zubP_42 14 = true := by decide
theorem zubBin_ok_42_15 : checkZubBinI zubCert_42 zubP_42 15 = true := by decide
theorem zubBin_ok_42_16 : checkZubBinI zubCert_42 zubP_42 16 = true := by decide
theorem zubBin_ok_42_17 : checkZubBinI zubCert_42 zubP_42 17 = true := by decide
theorem zubBin_ok_42_18 : checkZubBinI zubCert_42 zubP_42 18 = true := by decide
theorem zubBin_ok_42_19 : checkZubBinI zubCert_42 zubP_42 19 = true := by decide

end HermiteSVP.Bkz.JointDZData42
