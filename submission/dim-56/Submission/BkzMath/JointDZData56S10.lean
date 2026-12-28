import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_50 : checkZubBinI zubCert_56 zubP_56 50 = true := by decide
theorem zubBin_ok_56_51 : checkZubBinI zubCert_56 zubP_56 51 = true := by decide
theorem zubBin_ok_56_52 : checkZubBinI zubCert_56 zubP_56 52 = true := by decide
theorem zubBin_ok_56_53 : checkZubBinI zubCert_56 zubP_56 53 = true := by decide
theorem zubBin_ok_56_54 : checkZubBinI zubCert_56 zubP_56 54 = true := by decide

end HermiteSVP.Bkz.JointDZData56
