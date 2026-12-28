import Submission.BkzMath.JointDZData46Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData46
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_46_45 : checkZubBinI zubCert_46 zubP_46 45 = true := by decide
theorem zubBin_ok_46_46 : checkZubBinI zubCert_46 zubP_46 46 = true := by decide
theorem zubBin_ok_46_47 : checkZubBinI zubCert_46 zubP_46 47 = true := by decide
theorem zubBin_ok_46_48 : checkZubBinI zubCert_46 zubP_46 48 = true := by decide
theorem zubBin_ok_46_49 : checkZubBinI zubCert_46 zubP_46 49 = true := by decide

end HermiteSVP.Bkz.JointDZData46
