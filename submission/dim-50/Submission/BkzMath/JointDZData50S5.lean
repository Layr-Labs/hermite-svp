import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_50 : checkZubBinI zubCert_50 zubP_50 50 = true := by decide
theorem zubBin_ok_50_51 : checkZubBinI zubCert_50 zubP_50 51 = true := by decide
theorem zubBin_ok_50_52 : checkZubBinI zubCert_50 zubP_50 52 = true := by decide
theorem zubBin_ok_50_53 : checkZubBinI zubCert_50 zubP_50 53 = true := by decide
theorem zubBin_ok_50_54 : checkZubBinI zubCert_50 zubP_50 54 = true := by decide
theorem zubBin_ok_50_55 : checkZubBinI zubCert_50 zubP_50 55 = true := by decide
theorem zubBin_ok_50_56 : checkZubBinI zubCert_50 zubP_50 56 = true := by decide
theorem zubBin_ok_50_57 : checkZubBinI zubCert_50 zubP_50 57 = true := by decide
theorem zubBin_ok_50_58 : checkZubBinI zubCert_50 zubP_50 58 = true := by decide
theorem zubBin_ok_50_59 : checkZubBinI zubCert_50 zubP_50 59 = true := by decide

end HermiteSVP.Bkz.JointDZData50
