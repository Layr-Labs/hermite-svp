import Submission.BkzMath.JointDZData59Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData59
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_59_8 : checkZubBinI zubCert_59 zubP_59 8 = true := by decide
theorem zubBin_ok_59_9 : checkZubBinI zubCert_59 zubP_59 9 = true := by decide
theorem zubBin_ok_59_10 : checkZubBinI zubCert_59 zubP_59 10 = true := by decide
theorem zubBin_ok_59_11 : checkZubBinI zubCert_59 zubP_59 11 = true := by decide
theorem zubBin_ok_59_12 : checkZubBinI zubCert_59 zubP_59 12 = true := by decide
theorem zubBin_ok_59_13 : checkZubBinI zubCert_59 zubP_59 13 = true := by decide
theorem zubBin_ok_59_14 : checkZubBinI zubCert_59 zubP_59 14 = true := by decide
theorem zubBin_ok_59_15 : checkZubBinI zubCert_59 zubP_59 15 = true := by decide

end HermiteSVP.Bkz.JointDZData59
