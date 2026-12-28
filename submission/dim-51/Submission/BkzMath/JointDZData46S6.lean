import Submission.BkzMath.JointDZData46Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData46
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_46_30 : checkZubBinI zubCert_46 zubP_46 30 = true := by decide
theorem zubBin_ok_46_31 : checkZubBinI zubCert_46 zubP_46 31 = true := by decide
theorem zubBin_ok_46_32 : checkZubBinI zubCert_46 zubP_46 32 = true := by decide
theorem zubBin_ok_46_33 : checkZubBinI zubCert_46 zubP_46 33 = true := by decide
theorem zubBin_ok_46_34 : checkZubBinI zubCert_46 zubP_46 34 = true := by decide

end HermiteSVP.Bkz.JointDZData46
