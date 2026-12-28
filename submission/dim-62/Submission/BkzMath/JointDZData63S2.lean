import Submission.BkzMath.JointDZData63Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData63
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_63_10 : checkZubBinI zubCert_63 zubP_63 10 = true := by decide
theorem zubBin_ok_63_11 : checkZubBinI zubCert_63 zubP_63 11 = true := by decide

end HermiteSVP.Bkz.JointDZData63
