import Submission.BkzMath.JointDZData46Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData46
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_46_10 : checkZubBinI zubCert_46 zubP_46 10 = true := by decide
theorem zubBin_ok_46_11 : checkZubBinI zubCert_46 zubP_46 11 = true := by decide
theorem zubBin_ok_46_12 : checkZubBinI zubCert_46 zubP_46 12 = true := by decide
theorem zubBin_ok_46_13 : checkZubBinI zubCert_46 zubP_46 13 = true := by decide
theorem zubBin_ok_46_14 : checkZubBinI zubCert_46 zubP_46 14 = true := by decide

end HermiteSVP.Bkz.JointDZData46
