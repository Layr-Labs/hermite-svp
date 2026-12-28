import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_80 : checkZubBinI zubCert_50 zubP_50 80 = true := by decide
theorem zubBin_ok_50_81 : checkZubBinI zubCert_50 zubP_50 81 = true := by decide
theorem zubBin_ok_50_82 : checkZubBinI zubCert_50 zubP_50 82 = true := by decide
theorem zubBin_ok_50_83 : checkZubBinI zubCert_50 zubP_50 83 = true := by decide
theorem zubBin_ok_50_84 : checkZubBinI zubCert_50 zubP_50 84 = true := by decide
theorem zubBin_ok_50_85 : checkZubBinI zubCert_50 zubP_50 85 = true := by decide
theorem zubBin_ok_50_86 : checkZubBinI zubCert_50 zubP_50 86 = true := by decide
theorem zubBin_ok_50_87 : checkZubBinI zubCert_50 zubP_50 87 = true := by decide
theorem zubBin_ok_50_88 : checkZubBinI zubCert_50 zubP_50 88 = true := by decide
theorem zubBin_ok_50_89 : checkZubBinI zubCert_50 zubP_50 89 = true := by decide

end HermiteSVP.Bkz.JointDZData50
