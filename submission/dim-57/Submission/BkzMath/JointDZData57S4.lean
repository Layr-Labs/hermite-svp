import Submission.BkzMath.JointDZData57Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData57
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_57_20 : checkZubBinI zubCert_57 zubP_57 20 = true := by decide
theorem zubBin_ok_57_21 : checkZubBinI zubCert_57 zubP_57 21 = true := by decide

end HermiteSVP.Bkz.JointDZData57
