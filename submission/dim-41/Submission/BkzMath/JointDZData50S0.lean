import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_0 : checkZubBinI zubCert_50 zubP_50 0 = true := by decide
theorem zubBin_ok_50_1 : checkZubBinI zubCert_50 zubP_50 1 = true := by decide
theorem zubBin_ok_50_2 : checkZubBinI zubCert_50 zubP_50 2 = true := by decide
theorem zubBin_ok_50_3 : checkZubBinI zubCert_50 zubP_50 3 = true := by decide
theorem zubBin_ok_50_4 : checkZubBinI zubCert_50 zubP_50 4 = true := by decide
theorem zubBin_ok_50_5 : checkZubBinI zubCert_50 zubP_50 5 = true := by decide
theorem zubBin_ok_50_6 : checkZubBinI zubCert_50 zubP_50 6 = true := by decide
theorem zubBin_ok_50_7 : checkZubBinI zubCert_50 zubP_50 7 = true := by decide
theorem zubBin_ok_50_8 : checkZubBinI zubCert_50 zubP_50 8 = true := by decide
theorem zubBin_ok_50_9 : checkZubBinI zubCert_50 zubP_50 9 = true := by decide

end HermiteSVP.Bkz.JointDZData50
