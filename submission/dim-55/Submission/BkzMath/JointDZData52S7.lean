import Submission.BkzMath.JointDZData52Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData52
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_52_35 : checkZubBinI zubCert_52 zubP_52 35 = true := by decide
theorem zubBin_ok_52_36 : checkZubBinI zubCert_52 zubP_52 36 = true := by decide
theorem zubBin_ok_52_37 : checkZubBinI zubCert_52 zubP_52 37 = true := by decide
theorem zubBin_ok_52_38 : checkZubBinI zubCert_52 zubP_52 38 = true := by decide

end HermiteSVP.Bkz.JointDZData52
