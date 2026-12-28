import Submission.BkzMath.JointDZData52Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData52
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_52_0 : checkZubBinI zubCert_52 zubP_52 0 = true := by decide
theorem zubBin_ok_52_1 : checkZubBinI zubCert_52 zubP_52 1 = true := by decide
theorem zubBin_ok_52_2 : checkZubBinI zubCert_52 zubP_52 2 = true := by decide
theorem zubBin_ok_52_3 : checkZubBinI zubCert_52 zubP_52 3 = true := by decide
theorem zubBin_ok_52_4 : checkZubBinI zubCert_52 zubP_52 4 = true := by decide

end HermiteSVP.Bkz.JointDZData52
