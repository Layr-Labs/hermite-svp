import Submission.BkzMath.JointDZData57Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData57
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_57_0 : checkZubBinI zubCert_57 zubP_57 0 = true := by decide
theorem zubBin_ok_57_1 : checkZubBinI zubCert_57 zubP_57 1 = true := by decide
theorem zubBin_ok_57_2 : checkZubBinI zubCert_57 zubP_57 2 = true := by decide
theorem zubBin_ok_57_3 : checkZubBinI zubCert_57 zubP_57 3 = true := by decide
theorem zubBin_ok_57_4 : checkZubBinI zubCert_57 zubP_57 4 = true := by decide

end HermiteSVP.Bkz.JointDZData57
