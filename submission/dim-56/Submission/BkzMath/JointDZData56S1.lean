import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_5 : checkZubBinI zubCert_56 zubP_56 5 = true := by decide
theorem zubBin_ok_56_6 : checkZubBinI zubCert_56 zubP_56 6 = true := by decide
theorem zubBin_ok_56_7 : checkZubBinI zubCert_56 zubP_56 7 = true := by decide
theorem zubBin_ok_56_8 : checkZubBinI zubCert_56 zubP_56 8 = true := by decide
theorem zubBin_ok_56_9 : checkZubBinI zubCert_56 zubP_56 9 = true := by decide

end HermiteSVP.Bkz.JointDZData56
