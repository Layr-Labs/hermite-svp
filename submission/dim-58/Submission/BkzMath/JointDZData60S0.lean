import Submission.BkzMath.JointDZData60Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData60
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_60_0 : checkZubBinI zubCert_60 zubP_60 0 = true := by decide
theorem zubBin_ok_60_1 : checkZubBinI zubCert_60 zubP_60 1 = true := by decide
theorem zubBin_ok_60_2 : checkZubBinI zubCert_60 zubP_60 2 = true := by decide
theorem zubBin_ok_60_3 : checkZubBinI zubCert_60 zubP_60 3 = true := by decide
theorem zubBin_ok_60_4 : checkZubBinI zubCert_60 zubP_60 4 = true := by decide
theorem zubBin_ok_60_5 : checkZubBinI zubCert_60 zubP_60 5 = true := by decide
theorem zubBin_ok_60_6 : checkZubBinI zubCert_60 zubP_60 6 = true := by decide
theorem zubBin_ok_60_7 : checkZubBinI zubCert_60 zubP_60 7 = true := by decide

end HermiteSVP.Bkz.JointDZData60
