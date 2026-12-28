import Submission.BkzMath.JointDZData46Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData46
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_46_15 : checkZubBinI zubCert_46 zubP_46 15 = true := by decide
theorem zubBin_ok_46_16 : checkZubBinI zubCert_46 zubP_46 16 = true := by decide
theorem zubBin_ok_46_17 : checkZubBinI zubCert_46 zubP_46 17 = true := by decide
theorem zubBin_ok_46_18 : checkZubBinI zubCert_46 zubP_46 18 = true := by decide
theorem zubBin_ok_46_19 : checkZubBinI zubCert_46 zubP_46 19 = true := by decide

end HermiteSVP.Bkz.JointDZData46
