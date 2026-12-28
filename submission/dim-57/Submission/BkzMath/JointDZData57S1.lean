import Submission.BkzMath.JointDZData57Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData57
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_57_5 : checkZubBinI zubCert_57 zubP_57 5 = true := by decide
theorem zubBin_ok_57_6 : checkZubBinI zubCert_57 zubP_57 6 = true := by decide
theorem zubBin_ok_57_7 : checkZubBinI zubCert_57 zubP_57 7 = true := by decide
theorem zubBin_ok_57_8 : checkZubBinI zubCert_57 zubP_57 8 = true := by decide
theorem zubBin_ok_57_9 : checkZubBinI zubCert_57 zubP_57 9 = true := by decide

end HermiteSVP.Bkz.JointDZData57
