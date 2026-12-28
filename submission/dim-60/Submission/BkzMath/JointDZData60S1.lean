import Submission.BkzMath.JointDZData60Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData60
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_60_8 : checkZubBinI zubCert_60 zubP_60 8 = true := by decide
theorem zubBin_ok_60_9 : checkZubBinI zubCert_60 zubP_60 9 = true := by decide
theorem zubBin_ok_60_10 : checkZubBinI zubCert_60 zubP_60 10 = true := by decide
theorem zubBin_ok_60_11 : checkZubBinI zubCert_60 zubP_60 11 = true := by decide
theorem zubBin_ok_60_12 : checkZubBinI zubCert_60 zubP_60 12 = true := by decide
theorem zubBin_ok_60_13 : checkZubBinI zubCert_60 zubP_60 13 = true := by decide
theorem zubBin_ok_60_14 : checkZubBinI zubCert_60 zubP_60 14 = true := by decide
theorem zubBin_ok_60_15 : checkZubBinI zubCert_60 zubP_60 15 = true := by decide

end HermiteSVP.Bkz.JointDZData60
