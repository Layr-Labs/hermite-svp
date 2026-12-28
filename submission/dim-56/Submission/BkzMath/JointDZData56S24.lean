import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_120 : checkZubBinI zubCert_56 zubP_56 120 = true := by decide
theorem zubBin_ok_56_121 : checkZubBinI zubCert_56 zubP_56 121 = true := by decide
theorem zubBin_ok_56_122 : checkZubBinI zubCert_56 zubP_56 122 = true := by decide
theorem zubBin_ok_56_123 : checkZubBinI zubCert_56 zubP_56 123 = true := by decide
theorem zubBin_ok_56_124 : checkZubBinI zubCert_56 zubP_56 124 = true := by decide

end HermiteSVP.Bkz.JointDZData56
