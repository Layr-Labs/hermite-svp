import Submission.BkzMath.JointDZData51Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData51
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_51_20 : checkZubBinI zubCert_51 zubP_51 20 = true := by decide
theorem zubBin_ok_51_21 : checkZubBinI zubCert_51 zubP_51 21 = true := by decide
theorem zubBin_ok_51_22 : checkZubBinI zubCert_51 zubP_51 22 = true := by decide
theorem zubBin_ok_51_23 : checkZubBinI zubCert_51 zubP_51 23 = true := by decide
theorem zubBin_ok_51_24 : checkZubBinI zubCert_51 zubP_51 24 = true := by decide

end HermiteSVP.Bkz.JointDZData51
