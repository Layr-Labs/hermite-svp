import Submission.BkzMath.JointDZData46Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData46
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_46_20 : checkZubBinI zubCert_46 zubP_46 20 = true := by decide
theorem zubBin_ok_46_21 : checkZubBinI zubCert_46 zubP_46 21 = true := by decide
theorem zubBin_ok_46_22 : checkZubBinI zubCert_46 zubP_46 22 = true := by decide
theorem zubBin_ok_46_23 : checkZubBinI zubCert_46 zubP_46 23 = true := by decide
theorem zubBin_ok_46_24 : checkZubBinI zubCert_46 zubP_46 24 = true := by decide

end HermiteSVP.Bkz.JointDZData46
