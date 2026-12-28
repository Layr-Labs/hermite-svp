import Submission.BkzMath.JointDZData46Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData46
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_46_25 : checkZubBinI zubCert_46 zubP_46 25 = true := by decide
theorem zubBin_ok_46_26 : checkZubBinI zubCert_46 zubP_46 26 = true := by decide
theorem zubBin_ok_46_27 : checkZubBinI zubCert_46 zubP_46 27 = true := by decide
theorem zubBin_ok_46_28 : checkZubBinI zubCert_46 zubP_46 28 = true := by decide
theorem zubBin_ok_46_29 : checkZubBinI zubCert_46 zubP_46 29 = true := by decide

end HermiteSVP.Bkz.JointDZData46
