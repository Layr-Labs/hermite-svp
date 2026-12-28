import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_10 : checkZubBinI zubCert_50 zubP_50 10 = true := by decide
theorem zubBin_ok_50_11 : checkZubBinI zubCert_50 zubP_50 11 = true := by decide
theorem zubBin_ok_50_12 : checkZubBinI zubCert_50 zubP_50 12 = true := by decide
theorem zubBin_ok_50_13 : checkZubBinI zubCert_50 zubP_50 13 = true := by decide
theorem zubBin_ok_50_14 : checkZubBinI zubCert_50 zubP_50 14 = true := by decide
theorem zubBin_ok_50_15 : checkZubBinI zubCert_50 zubP_50 15 = true := by decide
theorem zubBin_ok_50_16 : checkZubBinI zubCert_50 zubP_50 16 = true := by decide
theorem zubBin_ok_50_17 : checkZubBinI zubCert_50 zubP_50 17 = true := by decide
theorem zubBin_ok_50_18 : checkZubBinI zubCert_50 zubP_50 18 = true := by decide
theorem zubBin_ok_50_19 : checkZubBinI zubCert_50 zubP_50 19 = true := by decide

end HermiteSVP.Bkz.JointDZData50
