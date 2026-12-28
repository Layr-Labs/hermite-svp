import Submission.BkzMath.JointDZData51Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData51
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_51_25 : checkZubBinI zubCert_51 zubP_51 25 = true := by decide
theorem zubBin_ok_51_26 : checkZubBinI zubCert_51 zubP_51 26 = true := by decide
theorem zubBin_ok_51_27 : checkZubBinI zubCert_51 zubP_51 27 = true := by decide
theorem zubBin_ok_51_28 : checkZubBinI zubCert_51 zubP_51 28 = true := by decide
theorem zubBin_ok_51_29 : checkZubBinI zubCert_51 zubP_51 29 = true := by decide

end HermiteSVP.Bkz.JointDZData51
