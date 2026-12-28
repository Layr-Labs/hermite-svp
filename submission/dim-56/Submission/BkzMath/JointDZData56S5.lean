import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_25 : checkZubBinI zubCert_56 zubP_56 25 = true := by decide
theorem zubBin_ok_56_26 : checkZubBinI zubCert_56 zubP_56 26 = true := by decide
theorem zubBin_ok_56_27 : checkZubBinI zubCert_56 zubP_56 27 = true := by decide
theorem zubBin_ok_56_28 : checkZubBinI zubCert_56 zubP_56 28 = true := by decide
theorem zubBin_ok_56_29 : checkZubBinI zubCert_56 zubP_56 29 = true := by decide

end HermiteSVP.Bkz.JointDZData56
