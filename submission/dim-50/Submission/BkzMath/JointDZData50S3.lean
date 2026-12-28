import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_30 : checkZubBinI zubCert_50 zubP_50 30 = true := by decide
theorem zubBin_ok_50_31 : checkZubBinI zubCert_50 zubP_50 31 = true := by decide
theorem zubBin_ok_50_32 : checkZubBinI zubCert_50 zubP_50 32 = true := by decide
theorem zubBin_ok_50_33 : checkZubBinI zubCert_50 zubP_50 33 = true := by decide
theorem zubBin_ok_50_34 : checkZubBinI zubCert_50 zubP_50 34 = true := by decide
theorem zubBin_ok_50_35 : checkZubBinI zubCert_50 zubP_50 35 = true := by decide
theorem zubBin_ok_50_36 : checkZubBinI zubCert_50 zubP_50 36 = true := by decide
theorem zubBin_ok_50_37 : checkZubBinI zubCert_50 zubP_50 37 = true := by decide
theorem zubBin_ok_50_38 : checkZubBinI zubCert_50 zubP_50 38 = true := by decide
theorem zubBin_ok_50_39 : checkZubBinI zubCert_50 zubP_50 39 = true := by decide

end HermiteSVP.Bkz.JointDZData50
