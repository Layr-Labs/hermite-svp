import Submission.BkzMath.JointDZData52Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData52
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_52_30 : checkZubBinI zubCert_52 zubP_52 30 = true := by decide
theorem zubBin_ok_52_31 : checkZubBinI zubCert_52 zubP_52 31 = true := by decide
theorem zubBin_ok_52_32 : checkZubBinI zubCert_52 zubP_52 32 = true := by decide
theorem zubBin_ok_52_33 : checkZubBinI zubCert_52 zubP_52 33 = true := by decide
theorem zubBin_ok_52_34 : checkZubBinI zubCert_52 zubP_52 34 = true := by decide

end HermiteSVP.Bkz.JointDZData52
