import Submission.BkzMath.JointDZData46Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData46
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_46_50 : checkZubBinI zubCert_46 zubP_46 50 = true := by decide
theorem zubBin_ok_46_51 : checkZubBinI zubCert_46 zubP_46 51 = true := by decide
theorem zubBin_ok_46_52 : checkZubBinI zubCert_46 zubP_46 52 = true := by decide
theorem zubBin_ok_46_53 : checkZubBinI zubCert_46 zubP_46 53 = true := by decide
theorem zubBin_ok_46_54 : checkZubBinI zubCert_46 zubP_46 54 = true := by decide

end HermiteSVP.Bkz.JointDZData46
