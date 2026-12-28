import Submission.BkzMath.JointDZData57Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData57
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_57_15 : checkZubBinI zubCert_57 zubP_57 15 = true := by decide
theorem zubBin_ok_57_16 : checkZubBinI zubCert_57 zubP_57 16 = true := by decide
theorem zubBin_ok_57_17 : checkZubBinI zubCert_57 zubP_57 17 = true := by decide
theorem zubBin_ok_57_18 : checkZubBinI zubCert_57 zubP_57 18 = true := by decide
theorem zubBin_ok_57_19 : checkZubBinI zubCert_57 zubP_57 19 = true := by decide

end HermiteSVP.Bkz.JointDZData57
