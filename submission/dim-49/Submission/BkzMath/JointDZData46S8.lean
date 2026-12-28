import Submission.BkzMath.JointDZData46Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData46
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_46_40 : checkZubBinI zubCert_46 zubP_46 40 = true := by decide
theorem zubBin_ok_46_41 : checkZubBinI zubCert_46 zubP_46 41 = true := by decide
theorem zubBin_ok_46_42 : checkZubBinI zubCert_46 zubP_46 42 = true := by decide
theorem zubBin_ok_46_43 : checkZubBinI zubCert_46 zubP_46 43 = true := by decide
theorem zubBin_ok_46_44 : checkZubBinI zubCert_46 zubP_46 44 = true := by decide

end HermiteSVP.Bkz.JointDZData46
