import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_60 : checkZubBinI zubCert_50 zubP_50 60 = true := by decide
theorem zubBin_ok_50_61 : checkZubBinI zubCert_50 zubP_50 61 = true := by decide
theorem zubBin_ok_50_62 : checkZubBinI zubCert_50 zubP_50 62 = true := by decide
theorem zubBin_ok_50_63 : checkZubBinI zubCert_50 zubP_50 63 = true := by decide
theorem zubBin_ok_50_64 : checkZubBinI zubCert_50 zubP_50 64 = true := by decide
theorem zubBin_ok_50_65 : checkZubBinI zubCert_50 zubP_50 65 = true := by decide
theorem zubBin_ok_50_66 : checkZubBinI zubCert_50 zubP_50 66 = true := by decide
theorem zubBin_ok_50_67 : checkZubBinI zubCert_50 zubP_50 67 = true := by decide
theorem zubBin_ok_50_68 : checkZubBinI zubCert_50 zubP_50 68 = true := by decide
theorem zubBin_ok_50_69 : checkZubBinI zubCert_50 zubP_50 69 = true := by decide

end HermiteSVP.Bkz.JointDZData50
