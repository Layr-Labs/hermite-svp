import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_105 : checkZubBinI zubCert_56 zubP_56 105 = true := by decide
theorem zubBin_ok_56_106 : checkZubBinI zubCert_56 zubP_56 106 = true := by decide
theorem zubBin_ok_56_107 : checkZubBinI zubCert_56 zubP_56 107 = true := by decide
theorem zubBin_ok_56_108 : checkZubBinI zubCert_56 zubP_56 108 = true := by decide
theorem zubBin_ok_56_109 : checkZubBinI zubCert_56 zubP_56 109 = true := by decide

end HermiteSVP.Bkz.JointDZData56
