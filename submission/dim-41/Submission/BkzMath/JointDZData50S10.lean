import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_100 : checkZubBinI zubCert_50 zubP_50 100 = true := by decide
theorem zubBin_ok_50_101 : checkZubBinI zubCert_50 zubP_50 101 = true := by decide
theorem zubBin_ok_50_102 : checkZubBinI zubCert_50 zubP_50 102 = true := by decide
theorem zubBin_ok_50_103 : checkZubBinI zubCert_50 zubP_50 103 = true := by decide
theorem zubBin_ok_50_104 : checkZubBinI zubCert_50 zubP_50 104 = true := by decide
theorem zubBin_ok_50_105 : checkZubBinI zubCert_50 zubP_50 105 = true := by decide
theorem zubBin_ok_50_106 : checkZubBinI zubCert_50 zubP_50 106 = true := by decide
theorem zubBin_ok_50_107 : checkZubBinI zubCert_50 zubP_50 107 = true := by decide
theorem zubBin_ok_50_108 : checkZubBinI zubCert_50 zubP_50 108 = true := by decide
theorem zubBin_ok_50_109 : checkZubBinI zubCert_50 zubP_50 109 = true := by decide

end HermiteSVP.Bkz.JointDZData50
