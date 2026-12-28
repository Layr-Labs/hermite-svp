import Submission.BkzMath.JointDZData51Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData51
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_51_0 : checkZubBinI zubCert_51 zubP_51 0 = true := by decide
theorem zubBin_ok_51_1 : checkZubBinI zubCert_51 zubP_51 1 = true := by decide
theorem zubBin_ok_51_2 : checkZubBinI zubCert_51 zubP_51 2 = true := by decide
theorem zubBin_ok_51_3 : checkZubBinI zubCert_51 zubP_51 3 = true := by decide
theorem zubBin_ok_51_4 : checkZubBinI zubCert_51 zubP_51 4 = true := by decide

end HermiteSVP.Bkz.JointDZData51
