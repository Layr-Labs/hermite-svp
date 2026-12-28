import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_55 : checkZubBinI zubCert_56 zubP_56 55 = true := by decide
theorem zubBin_ok_56_56 : checkZubBinI zubCert_56 zubP_56 56 = true := by decide
theorem zubBin_ok_56_57 : checkZubBinI zubCert_56 zubP_56 57 = true := by decide
theorem zubBin_ok_56_58 : checkZubBinI zubCert_56 zubP_56 58 = true := by decide
theorem zubBin_ok_56_59 : checkZubBinI zubCert_56 zubP_56 59 = true := by decide

end HermiteSVP.Bkz.JointDZData56
