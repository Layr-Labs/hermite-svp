import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_130 : checkZubBinI zubCert_56 zubP_56 130 = true := by decide
theorem zubBin_ok_56_131 : checkZubBinI zubCert_56 zubP_56 131 = true := by decide
theorem zubBin_ok_56_132 : checkZubBinI zubCert_56 zubP_56 132 = true := by decide
theorem zubBin_ok_56_133 : checkZubBinI zubCert_56 zubP_56 133 = true := by decide
theorem zubBin_ok_56_134 : checkZubBinI zubCert_56 zubP_56 134 = true := by decide

end HermiteSVP.Bkz.JointDZData56
