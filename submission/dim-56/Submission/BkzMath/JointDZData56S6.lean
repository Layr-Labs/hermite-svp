import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_30 : checkZubBinI zubCert_56 zubP_56 30 = true := by decide
theorem zubBin_ok_56_31 : checkZubBinI zubCert_56 zubP_56 31 = true := by decide
theorem zubBin_ok_56_32 : checkZubBinI zubCert_56 zubP_56 32 = true := by decide
theorem zubBin_ok_56_33 : checkZubBinI zubCert_56 zubP_56 33 = true := by decide
theorem zubBin_ok_56_34 : checkZubBinI zubCert_56 zubP_56 34 = true := by decide

end HermiteSVP.Bkz.JointDZData56
