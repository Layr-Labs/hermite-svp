import Submission.BkzMath.JointDZData51Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData51
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_51_30 : checkZubBinI zubCert_51 zubP_51 30 = true := by decide
theorem zubBin_ok_51_31 : checkZubBinI zubCert_51 zubP_51 31 = true := by decide
theorem zubBin_ok_51_32 : checkZubBinI zubCert_51 zubP_51 32 = true := by decide
theorem zubBin_ok_51_33 : checkZubBinI zubCert_51 zubP_51 33 = true := by decide
theorem zubBin_ok_51_34 : checkZubBinI zubCert_51 zubP_51 34 = true := by decide

end HermiteSVP.Bkz.JointDZData51
