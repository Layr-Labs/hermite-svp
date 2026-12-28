import Submission.BkzMath.JointDZData52Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData52
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_52_20 : checkZubBinI zubCert_52 zubP_52 20 = true := by decide
theorem zubBin_ok_52_21 : checkZubBinI zubCert_52 zubP_52 21 = true := by decide
theorem zubBin_ok_52_22 : checkZubBinI zubCert_52 zubP_52 22 = true := by decide
theorem zubBin_ok_52_23 : checkZubBinI zubCert_52 zubP_52 23 = true := by decide
theorem zubBin_ok_52_24 : checkZubBinI zubCert_52 zubP_52 24 = true := by decide

end HermiteSVP.Bkz.JointDZData52
