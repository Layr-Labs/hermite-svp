import Submission.BkzMath.JointDZData62Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData62
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_62_5 : checkZubBinI zubCert_62 zubP_62 5 = true := by decide
theorem zubBin_ok_62_6 : checkZubBinI zubCert_62 zubP_62 6 = true := by decide
theorem zubBin_ok_62_7 : checkZubBinI zubCert_62 zubP_62 7 = true := by decide

end HermiteSVP.Bkz.JointDZData62
