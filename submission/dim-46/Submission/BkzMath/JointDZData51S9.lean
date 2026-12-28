import Submission.BkzMath.JointDZData51Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData51
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_51_45 : checkZubBinI zubCert_51 zubP_51 45 = true := by decide
theorem zubBin_ok_51_46 : checkZubBinI zubCert_51 zubP_51 46 = true := by decide
theorem zubBin_ok_51_47 : checkZubBinI zubCert_51 zubP_51 47 = true := by decide
theorem zubBin_ok_51_48 : checkZubBinI zubCert_51 zubP_51 48 = true := by decide
theorem zubBin_ok_51_49 : checkZubBinI zubCert_51 zubP_51 49 = true := by decide

end HermiteSVP.Bkz.JointDZData51
