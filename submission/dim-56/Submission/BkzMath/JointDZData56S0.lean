import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_0 : checkZubBinI zubCert_56 zubP_56 0 = true := by decide
theorem zubBin_ok_56_1 : checkZubBinI zubCert_56 zubP_56 1 = true := by decide
theorem zubBin_ok_56_2 : checkZubBinI zubCert_56 zubP_56 2 = true := by decide
theorem zubBin_ok_56_3 : checkZubBinI zubCert_56 zubP_56 3 = true := by decide
theorem zubBin_ok_56_4 : checkZubBinI zubCert_56 zubP_56 4 = true := by decide

end HermiteSVP.Bkz.JointDZData56
