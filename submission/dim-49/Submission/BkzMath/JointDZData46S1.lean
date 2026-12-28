import Submission.BkzMath.JointDZData46Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData46
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_46_5 : checkZubBinI zubCert_46 zubP_46 5 = true := by decide
theorem zubBin_ok_46_6 : checkZubBinI zubCert_46 zubP_46 6 = true := by decide
theorem zubBin_ok_46_7 : checkZubBinI zubCert_46 zubP_46 7 = true := by decide
theorem zubBin_ok_46_8 : checkZubBinI zubCert_46 zubP_46 8 = true := by decide
theorem zubBin_ok_46_9 : checkZubBinI zubCert_46 zubP_46 9 = true := by decide

end HermiteSVP.Bkz.JointDZData46
