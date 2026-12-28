import Submission.BkzMath.JointDZData62Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData62
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_62_0 : checkZubBinI zubCert_62 zubP_62 0 = true := by decide
theorem zubBin_ok_62_1 : checkZubBinI zubCert_62 zubP_62 1 = true := by decide
theorem zubBin_ok_62_2 : checkZubBinI zubCert_62 zubP_62 2 = true := by decide
theorem zubBin_ok_62_3 : checkZubBinI zubCert_62 zubP_62 3 = true := by decide
theorem zubBin_ok_62_4 : checkZubBinI zubCert_62 zubP_62 4 = true := by decide

end HermiteSVP.Bkz.JointDZData62
