import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_90 : checkZubBinI zubCert_50 zubP_50 90 = true := by decide
theorem zubBin_ok_50_91 : checkZubBinI zubCert_50 zubP_50 91 = true := by decide
theorem zubBin_ok_50_92 : checkZubBinI zubCert_50 zubP_50 92 = true := by decide
theorem zubBin_ok_50_93 : checkZubBinI zubCert_50 zubP_50 93 = true := by decide
theorem zubBin_ok_50_94 : checkZubBinI zubCert_50 zubP_50 94 = true := by decide
theorem zubBin_ok_50_95 : checkZubBinI zubCert_50 zubP_50 95 = true := by decide
theorem zubBin_ok_50_96 : checkZubBinI zubCert_50 zubP_50 96 = true := by decide
theorem zubBin_ok_50_97 : checkZubBinI zubCert_50 zubP_50 97 = true := by decide
theorem zubBin_ok_50_98 : checkZubBinI zubCert_50 zubP_50 98 = true := by decide
theorem zubBin_ok_50_99 : checkZubBinI zubCert_50 zubP_50 99 = true := by decide

end HermiteSVP.Bkz.JointDZData50
