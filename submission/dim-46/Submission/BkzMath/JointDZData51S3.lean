import Submission.BkzMath.JointDZData51Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData51
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_51_15 : checkZubBinI zubCert_51 zubP_51 15 = true := by decide
theorem zubBin_ok_51_16 : checkZubBinI zubCert_51 zubP_51 16 = true := by decide
theorem zubBin_ok_51_17 : checkZubBinI zubCert_51 zubP_51 17 = true := by decide
theorem zubBin_ok_51_18 : checkZubBinI zubCert_51 zubP_51 18 = true := by decide
theorem zubBin_ok_51_19 : checkZubBinI zubCert_51 zubP_51 19 = true := by decide

end HermiteSVP.Bkz.JointDZData51
