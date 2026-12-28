import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_120 : checkZubBinI zubCert_50 zubP_50 120 = true := by decide
theorem zubBin_ok_50_121 : checkZubBinI zubCert_50 zubP_50 121 = true := by decide
theorem zubBin_ok_50_122 : checkZubBinI zubCert_50 zubP_50 122 = true := by decide
theorem zubBin_ok_50_123 : checkZubBinI zubCert_50 zubP_50 123 = true := by decide
theorem zubBin_ok_50_124 : checkZubBinI zubCert_50 zubP_50 124 = true := by decide
theorem zubBin_ok_50_125 : checkZubBinI zubCert_50 zubP_50 125 = true := by decide
theorem zubBin_ok_50_126 : checkZubBinI zubCert_50 zubP_50 126 = true := by decide
theorem zubBin_ok_50_127 : checkZubBinI zubCert_50 zubP_50 127 = true := by decide
theorem zubBin_ok_50_128 : checkZubBinI zubCert_50 zubP_50 128 = true := by decide
theorem zubBin_ok_50_129 : checkZubBinI zubCert_50 zubP_50 129 = true := by decide

end HermiteSVP.Bkz.JointDZData50
