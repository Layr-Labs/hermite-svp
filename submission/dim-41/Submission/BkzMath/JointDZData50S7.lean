import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_70 : checkZubBinI zubCert_50 zubP_50 70 = true := by decide
theorem zubBin_ok_50_71 : checkZubBinI zubCert_50 zubP_50 71 = true := by decide
theorem zubBin_ok_50_72 : checkZubBinI zubCert_50 zubP_50 72 = true := by decide
theorem zubBin_ok_50_73 : checkZubBinI zubCert_50 zubP_50 73 = true := by decide
theorem zubBin_ok_50_74 : checkZubBinI zubCert_50 zubP_50 74 = true := by decide
theorem zubBin_ok_50_75 : checkZubBinI zubCert_50 zubP_50 75 = true := by decide
theorem zubBin_ok_50_76 : checkZubBinI zubCert_50 zubP_50 76 = true := by decide
theorem zubBin_ok_50_77 : checkZubBinI zubCert_50 zubP_50 77 = true := by decide
theorem zubBin_ok_50_78 : checkZubBinI zubCert_50 zubP_50 78 = true := by decide
theorem zubBin_ok_50_79 : checkZubBinI zubCert_50 zubP_50 79 = true := by decide

end HermiteSVP.Bkz.JointDZData50
