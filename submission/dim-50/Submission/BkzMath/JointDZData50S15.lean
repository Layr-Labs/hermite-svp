import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_150 : checkZubBinI zubCert_50 zubP_50 150 = true := by decide
theorem zubBin_ok_50_151 : checkZubBinI zubCert_50 zubP_50 151 = true := by decide

end HermiteSVP.Bkz.JointDZData50
