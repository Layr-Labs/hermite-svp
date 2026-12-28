import Submission.BkzMath.JointDZData52Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData52
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_52_5 : checkZubBinI zubCert_52 zubP_52 5 = true := by decide
theorem zubBin_ok_52_6 : checkZubBinI zubCert_52 zubP_52 6 = true := by decide
theorem zubBin_ok_52_7 : checkZubBinI zubCert_52 zubP_52 7 = true := by decide
theorem zubBin_ok_52_8 : checkZubBinI zubCert_52 zubP_52 8 = true := by decide
theorem zubBin_ok_52_9 : checkZubBinI zubCert_52 zubP_52 9 = true := by decide

end HermiteSVP.Bkz.JointDZData52
