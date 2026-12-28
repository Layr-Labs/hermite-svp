import Submission.BkzMath.JointDZData59Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData59
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_59_24 : checkZubBinI zubCert_59 zubP_59 24 = true := by decide
theorem zubBin_ok_59_25 : checkZubBinI zubCert_59 zubP_59 25 = true := by decide
theorem zubBin_ok_59_26 : checkZubBinI zubCert_59 zubP_59 26 = true := by decide
theorem zubBin_ok_59_27 : checkZubBinI zubCert_59 zubP_59 27 = true := by decide
theorem zubBin_ok_59_28 : checkZubBinI zubCert_59 zubP_59 28 = true := by decide
theorem zubBin_ok_59_29 : checkZubBinI zubCert_59 zubP_59 29 = true := by decide
theorem zubBin_ok_59_30 : checkZubBinI zubCert_59 zubP_59 30 = true := by decide
theorem zubBin_ok_59_31 : checkZubBinI zubCert_59 zubP_59 31 = true := by decide

end HermiteSVP.Bkz.JointDZData59
