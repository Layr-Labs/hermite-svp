import Submission.BkzMath.JointDZData59Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData59
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_59_0 : checkZubBinI zubCert_59 zubP_59 0 = true := by decide
theorem zubBin_ok_59_1 : checkZubBinI zubCert_59 zubP_59 1 = true := by decide
theorem zubBin_ok_59_2 : checkZubBinI zubCert_59 zubP_59 2 = true := by decide
theorem zubBin_ok_59_3 : checkZubBinI zubCert_59 zubP_59 3 = true := by decide
theorem zubBin_ok_59_4 : checkZubBinI zubCert_59 zubP_59 4 = true := by decide
theorem zubBin_ok_59_5 : checkZubBinI zubCert_59 zubP_59 5 = true := by decide
theorem zubBin_ok_59_6 : checkZubBinI zubCert_59 zubP_59 6 = true := by decide
theorem zubBin_ok_59_7 : checkZubBinI zubCert_59 zubP_59 7 = true := by decide

end HermiteSVP.Bkz.JointDZData59
