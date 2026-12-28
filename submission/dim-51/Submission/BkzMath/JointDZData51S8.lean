import Submission.BkzMath.JointDZData51Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData51
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_51_40 : checkZubBinI zubCert_51 zubP_51 40 = true := by decide
theorem zubBin_ok_51_41 : checkZubBinI zubCert_51 zubP_51 41 = true := by decide
theorem zubBin_ok_51_42 : checkZubBinI zubCert_51 zubP_51 42 = true := by decide
theorem zubBin_ok_51_43 : checkZubBinI zubCert_51 zubP_51 43 = true := by decide
theorem zubBin_ok_51_44 : checkZubBinI zubCert_51 zubP_51 44 = true := by decide

end HermiteSVP.Bkz.JointDZData51
