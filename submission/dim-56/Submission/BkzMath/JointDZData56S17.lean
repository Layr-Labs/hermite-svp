import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_85 : checkZubBinI zubCert_56 zubP_56 85 = true := by decide
theorem zubBin_ok_56_86 : checkZubBinI zubCert_56 zubP_56 86 = true := by decide
theorem zubBin_ok_56_87 : checkZubBinI zubCert_56 zubP_56 87 = true := by decide
theorem zubBin_ok_56_88 : checkZubBinI zubCert_56 zubP_56 88 = true := by decide
theorem zubBin_ok_56_89 : checkZubBinI zubCert_56 zubP_56 89 = true := by decide

end HermiteSVP.Bkz.JointDZData56
