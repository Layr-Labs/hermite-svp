import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_140 : checkZubBinI zubCert_50 zubP_50 140 = true := by decide
theorem zubBin_ok_50_141 : checkZubBinI zubCert_50 zubP_50 141 = true := by decide
theorem zubBin_ok_50_142 : checkZubBinI zubCert_50 zubP_50 142 = true := by decide
theorem zubBin_ok_50_143 : checkZubBinI zubCert_50 zubP_50 143 = true := by decide
theorem zubBin_ok_50_144 : checkZubBinI zubCert_50 zubP_50 144 = true := by decide
theorem zubBin_ok_50_145 : checkZubBinI zubCert_50 zubP_50 145 = true := by decide
theorem zubBin_ok_50_146 : checkZubBinI zubCert_50 zubP_50 146 = true := by decide
theorem zubBin_ok_50_147 : checkZubBinI zubCert_50 zubP_50 147 = true := by decide
theorem zubBin_ok_50_148 : checkZubBinI zubCert_50 zubP_50 148 = true := by decide
theorem zubBin_ok_50_149 : checkZubBinI zubCert_50 zubP_50 149 = true := by decide

end HermiteSVP.Bkz.JointDZData50
