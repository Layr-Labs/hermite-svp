import Submission.BkzMath.JointDZData42Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData42
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_42_0 : checkZubBinI zubCert_42 zubP_42 0 = true := by decide
theorem zubBin_ok_42_1 : checkZubBinI zubCert_42 zubP_42 1 = true := by decide
theorem zubBin_ok_42_2 : checkZubBinI zubCert_42 zubP_42 2 = true := by decide
theorem zubBin_ok_42_3 : checkZubBinI zubCert_42 zubP_42 3 = true := by decide
theorem zubBin_ok_42_4 : checkZubBinI zubCert_42 zubP_42 4 = true := by decide
theorem zubBin_ok_42_5 : checkZubBinI zubCert_42 zubP_42 5 = true := by decide
theorem zubBin_ok_42_6 : checkZubBinI zubCert_42 zubP_42 6 = true := by decide
theorem zubBin_ok_42_7 : checkZubBinI zubCert_42 zubP_42 7 = true := by decide
theorem zubBin_ok_42_8 : checkZubBinI zubCert_42 zubP_42 8 = true := by decide
theorem zubBin_ok_42_9 : checkZubBinI zubCert_42 zubP_42 9 = true := by decide

end HermiteSVP.Bkz.JointDZData42
