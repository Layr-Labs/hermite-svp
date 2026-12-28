import Submission.BkzMath.JointDZData46Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData46
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_46_35 : checkZubBinI zubCert_46 zubP_46 35 = true := by decide
theorem zubBin_ok_46_36 : checkZubBinI zubCert_46 zubP_46 36 = true := by decide
theorem zubBin_ok_46_37 : checkZubBinI zubCert_46 zubP_46 37 = true := by decide
theorem zubBin_ok_46_38 : checkZubBinI zubCert_46 zubP_46 38 = true := by decide
theorem zubBin_ok_46_39 : checkZubBinI zubCert_46 zubP_46 39 = true := by decide

end HermiteSVP.Bkz.JointDZData46
