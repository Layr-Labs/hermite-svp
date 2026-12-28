import Submission.BkzMath.JointDZData52Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData52
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_52_10 : checkZubBinI zubCert_52 zubP_52 10 = true := by decide
theorem zubBin_ok_52_11 : checkZubBinI zubCert_52 zubP_52 11 = true := by decide
theorem zubBin_ok_52_12 : checkZubBinI zubCert_52 zubP_52 12 = true := by decide
theorem zubBin_ok_52_13 : checkZubBinI zubCert_52 zubP_52 13 = true := by decide
theorem zubBin_ok_52_14 : checkZubBinI zubCert_52 zubP_52 14 = true := by decide

end HermiteSVP.Bkz.JointDZData52
