import Submission.BkzMath.JointDZData52Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData52
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_52_25 : checkZubBinI zubCert_52 zubP_52 25 = true := by decide
theorem zubBin_ok_52_26 : checkZubBinI zubCert_52 zubP_52 26 = true := by decide
theorem zubBin_ok_52_27 : checkZubBinI zubCert_52 zubP_52 27 = true := by decide
theorem zubBin_ok_52_28 : checkZubBinI zubCert_52 zubP_52 28 = true := by decide
theorem zubBin_ok_52_29 : checkZubBinI zubCert_52 zubP_52 29 = true := by decide

end HermiteSVP.Bkz.JointDZData52
