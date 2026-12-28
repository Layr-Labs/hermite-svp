import Submission.BkzMath.JointDZData59Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData59
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_59_16 : checkZubBinI zubCert_59 zubP_59 16 = true := by decide
theorem zubBin_ok_59_17 : checkZubBinI zubCert_59 zubP_59 17 = true := by decide
theorem zubBin_ok_59_18 : checkZubBinI zubCert_59 zubP_59 18 = true := by decide
theorem zubBin_ok_59_19 : checkZubBinI zubCert_59 zubP_59 19 = true := by decide
theorem zubBin_ok_59_20 : checkZubBinI zubCert_59 zubP_59 20 = true := by decide
theorem zubBin_ok_59_21 : checkZubBinI zubCert_59 zubP_59 21 = true := by decide
theorem zubBin_ok_59_22 : checkZubBinI zubCert_59 zubP_59 22 = true := by decide
theorem zubBin_ok_59_23 : checkZubBinI zubCert_59 zubP_59 23 = true := by decide

end HermiteSVP.Bkz.JointDZData59
