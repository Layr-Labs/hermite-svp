import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_10 : checkZubBinI zubCert_56 zubP_56 10 = true := by decide
theorem zubBin_ok_56_11 : checkZubBinI zubCert_56 zubP_56 11 = true := by decide
theorem zubBin_ok_56_12 : checkZubBinI zubCert_56 zubP_56 12 = true := by decide
theorem zubBin_ok_56_13 : checkZubBinI zubCert_56 zubP_56 13 = true := by decide
theorem zubBin_ok_56_14 : checkZubBinI zubCert_56 zubP_56 14 = true := by decide

end HermiteSVP.Bkz.JointDZData56
