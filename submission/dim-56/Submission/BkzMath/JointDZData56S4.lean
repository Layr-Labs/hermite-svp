import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_20 : checkZubBinI zubCert_56 zubP_56 20 = true := by decide
theorem zubBin_ok_56_21 : checkZubBinI zubCert_56 zubP_56 21 = true := by decide
theorem zubBin_ok_56_22 : checkZubBinI zubCert_56 zubP_56 22 = true := by decide
theorem zubBin_ok_56_23 : checkZubBinI zubCert_56 zubP_56 23 = true := by decide
theorem zubBin_ok_56_24 : checkZubBinI zubCert_56 zubP_56 24 = true := by decide

end HermiteSVP.Bkz.JointDZData56
