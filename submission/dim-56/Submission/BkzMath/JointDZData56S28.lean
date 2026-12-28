import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_140 : checkZubBinI zubCert_56 zubP_56 140 = true := by decide
theorem zubBin_ok_56_141 : checkZubBinI zubCert_56 zubP_56 141 = true := by decide

end HermiteSVP.Bkz.JointDZData56
