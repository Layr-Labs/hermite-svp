import Submission.BkzMath.JointDZData51Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData51
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_51_35 : checkZubBinI zubCert_51 zubP_51 35 = true := by decide
theorem zubBin_ok_51_36 : checkZubBinI zubCert_51 zubP_51 36 = true := by decide
theorem zubBin_ok_51_37 : checkZubBinI zubCert_51 zubP_51 37 = true := by decide
theorem zubBin_ok_51_38 : checkZubBinI zubCert_51 zubP_51 38 = true := by decide
theorem zubBin_ok_51_39 : checkZubBinI zubCert_51 zubP_51 39 = true := by decide

end HermiteSVP.Bkz.JointDZData51
