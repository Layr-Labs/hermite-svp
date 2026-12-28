import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_115 : checkZubBinI zubCert_56 zubP_56 115 = true := by decide
theorem zubBin_ok_56_116 : checkZubBinI zubCert_56 zubP_56 116 = true := by decide
theorem zubBin_ok_56_117 : checkZubBinI zubCert_56 zubP_56 117 = true := by decide
theorem zubBin_ok_56_118 : checkZubBinI zubCert_56 zubP_56 118 = true := by decide
theorem zubBin_ok_56_119 : checkZubBinI zubCert_56 zubP_56 119 = true := by decide

end HermiteSVP.Bkz.JointDZData56
