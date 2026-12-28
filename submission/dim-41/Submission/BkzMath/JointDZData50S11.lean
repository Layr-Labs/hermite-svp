import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_110 : checkZubBinI zubCert_50 zubP_50 110 = true := by decide
theorem zubBin_ok_50_111 : checkZubBinI zubCert_50 zubP_50 111 = true := by decide
theorem zubBin_ok_50_112 : checkZubBinI zubCert_50 zubP_50 112 = true := by decide
theorem zubBin_ok_50_113 : checkZubBinI zubCert_50 zubP_50 113 = true := by decide
theorem zubBin_ok_50_114 : checkZubBinI zubCert_50 zubP_50 114 = true := by decide
theorem zubBin_ok_50_115 : checkZubBinI zubCert_50 zubP_50 115 = true := by decide
theorem zubBin_ok_50_116 : checkZubBinI zubCert_50 zubP_50 116 = true := by decide
theorem zubBin_ok_50_117 : checkZubBinI zubCert_50 zubP_50 117 = true := by decide
theorem zubBin_ok_50_118 : checkZubBinI zubCert_50 zubP_50 118 = true := by decide
theorem zubBin_ok_50_119 : checkZubBinI zubCert_50 zubP_50 119 = true := by decide

end HermiteSVP.Bkz.JointDZData50
