import Submission.BkzMath.JointDZData61Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData61
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_61_5 : checkZubBinI zubCert_61 zubP_61 5 = true := by decide
theorem zubBin_ok_61_6 : checkZubBinI zubCert_61 zubP_61 6 = true := by decide
theorem zubBin_ok_61_7 : checkZubBinI zubCert_61 zubP_61 7 = true := by decide

end HermiteSVP.Bkz.JointDZData61
