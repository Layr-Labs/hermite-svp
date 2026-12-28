import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_50_40 : checkZubBinI zubCert_50 zubP_50 40 = true := by decide
theorem zubBin_ok_50_41 : checkZubBinI zubCert_50 zubP_50 41 = true := by decide
theorem zubBin_ok_50_42 : checkZubBinI zubCert_50 zubP_50 42 = true := by decide
theorem zubBin_ok_50_43 : checkZubBinI zubCert_50 zubP_50 43 = true := by decide
theorem zubBin_ok_50_44 : checkZubBinI zubCert_50 zubP_50 44 = true := by decide
theorem zubBin_ok_50_45 : checkZubBinI zubCert_50 zubP_50 45 = true := by decide
theorem zubBin_ok_50_46 : checkZubBinI zubCert_50 zubP_50 46 = true := by decide
theorem zubBin_ok_50_47 : checkZubBinI zubCert_50 zubP_50 47 = true := by decide
theorem zubBin_ok_50_48 : checkZubBinI zubCert_50 zubP_50 48 = true := by decide
theorem zubBin_ok_50_49 : checkZubBinI zubCert_50 zubP_50 49 = true := by decide

end HermiteSVP.Bkz.JointDZData50
