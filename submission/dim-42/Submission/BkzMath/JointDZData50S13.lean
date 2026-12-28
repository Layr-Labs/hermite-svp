import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_130 : checkZubBinI zubCert_50 zubP_50 130 = true := by decide
theorem zubBin_ok_50_131 : checkZubBinI zubCert_50 zubP_50 131 = true := by decide
theorem zubBin_ok_50_132 : checkZubBinI zubCert_50 zubP_50 132 = true := by decide
theorem zubBin_ok_50_133 : checkZubBinI zubCert_50 zubP_50 133 = true := by decide
theorem zubBin_ok_50_134 : checkZubBinI zubCert_50 zubP_50 134 = true := by decide
theorem zubBin_ok_50_135 : checkZubBinI zubCert_50 zubP_50 135 = true := by decide
theorem zubBin_ok_50_136 : checkZubBinI zubCert_50 zubP_50 136 = true := by decide
theorem zubBin_ok_50_137 : checkZubBinI zubCert_50 zubP_50 137 = true := by decide
theorem zubBin_ok_50_138 : checkZubBinI zubCert_50 zubP_50 138 = true := by decide
theorem zubBin_ok_50_139 : checkZubBinI zubCert_50 zubP_50 139 = true := by decide

end HermiteSVP.Bkz.JointDZData50
