import Submission.BkzMath.JointDZData51Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData51
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_51_50 : checkZubBinI zubCert_51 zubP_51 50 = true := by decide
theorem zubBin_ok_51_51 : checkZubBinI zubCert_51 zubP_51 51 = true := by decide
theorem zubBin_ok_51_52 : checkZubBinI zubCert_51 zubP_51 52 = true := by decide
theorem zubBin_ok_51_53 : checkZubBinI zubCert_51 zubP_51 53 = true := by decide
theorem zubBin_ok_51_54 : checkZubBinI zubCert_51 zubP_51 54 = true := by decide

end HermiteSVP.Bkz.JointDZData51
