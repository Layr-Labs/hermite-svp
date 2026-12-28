import Submission.BkzMath.JointDZData46Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData46
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_46_0 : checkZubBinI zubCert_46 zubP_46 0 = true := by decide
theorem zubBin_ok_46_1 : checkZubBinI zubCert_46 zubP_46 1 = true := by decide
theorem zubBin_ok_46_2 : checkZubBinI zubCert_46 zubP_46 2 = true := by decide
theorem zubBin_ok_46_3 : checkZubBinI zubCert_46 zubP_46 3 = true := by decide
theorem zubBin_ok_46_4 : checkZubBinI zubCert_46 zubP_46 4 = true := by decide

end HermiteSVP.Bkz.JointDZData46
