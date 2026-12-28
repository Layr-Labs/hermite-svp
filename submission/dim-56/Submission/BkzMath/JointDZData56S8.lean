import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_40 : checkZubBinI zubCert_56 zubP_56 40 = true := by decide
theorem zubBin_ok_56_41 : checkZubBinI zubCert_56 zubP_56 41 = true := by decide
theorem zubBin_ok_56_42 : checkZubBinI zubCert_56 zubP_56 42 = true := by decide
theorem zubBin_ok_56_43 : checkZubBinI zubCert_56 zubP_56 43 = true := by decide
theorem zubBin_ok_56_44 : checkZubBinI zubCert_56 zubP_56 44 = true := by decide

end HermiteSVP.Bkz.JointDZData56
