import Submission.BkzMath.JointDZData52Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData52
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_52_15 : checkZubBinI zubCert_52 zubP_52 15 = true := by decide
theorem zubBin_ok_52_16 : checkZubBinI zubCert_52 zubP_52 16 = true := by decide
theorem zubBin_ok_52_17 : checkZubBinI zubCert_52 zubP_52 17 = true := by decide
theorem zubBin_ok_52_18 : checkZubBinI zubCert_52 zubP_52 18 = true := by decide
theorem zubBin_ok_52_19 : checkZubBinI zubCert_52 zubP_52 19 = true := by decide

end HermiteSVP.Bkz.JointDZData52
