import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_125 : checkZubBinI zubCert_56 zubP_56 125 = true := by decide
theorem zubBin_ok_56_126 : checkZubBinI zubCert_56 zubP_56 126 = true := by decide
theorem zubBin_ok_56_127 : checkZubBinI zubCert_56 zubP_56 127 = true := by decide
theorem zubBin_ok_56_128 : checkZubBinI zubCert_56 zubP_56 128 = true := by decide
theorem zubBin_ok_56_129 : checkZubBinI zubCert_56 zubP_56 129 = true := by decide

end HermiteSVP.Bkz.JointDZData56
