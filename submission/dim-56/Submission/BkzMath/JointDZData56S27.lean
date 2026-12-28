import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_135 : checkZubBinI zubCert_56 zubP_56 135 = true := by decide
theorem zubBin_ok_56_136 : checkZubBinI zubCert_56 zubP_56 136 = true := by decide
theorem zubBin_ok_56_137 : checkZubBinI zubCert_56 zubP_56 137 = true := by decide
theorem zubBin_ok_56_138 : checkZubBinI zubCert_56 zubP_56 138 = true := by decide
theorem zubBin_ok_56_139 : checkZubBinI zubCert_56 zubP_56 139 = true := by decide

end HermiteSVP.Bkz.JointDZData56
