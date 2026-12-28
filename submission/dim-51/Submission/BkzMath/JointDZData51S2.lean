import Submission.BkzMath.JointDZData51Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData51
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_51_10 : checkZubBinI zubCert_51 zubP_51 10 = true := by decide
theorem zubBin_ok_51_11 : checkZubBinI zubCert_51 zubP_51 11 = true := by decide
theorem zubBin_ok_51_12 : checkZubBinI zubCert_51 zubP_51 12 = true := by decide
theorem zubBin_ok_51_13 : checkZubBinI zubCert_51 zubP_51 13 = true := by decide
theorem zubBin_ok_51_14 : checkZubBinI zubCert_51 zubP_51 14 = true := by decide

end HermiteSVP.Bkz.JointDZData51
