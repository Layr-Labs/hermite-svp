import Submission.BkzMath.JointDZData60Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData60
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_60_24 : checkZubBinI zubCert_60 zubP_60 24 = true := by decide
theorem zubBin_ok_60_25 : checkZubBinI zubCert_60 zubP_60 25 = true := by decide
theorem zubBin_ok_60_26 : checkZubBinI zubCert_60 zubP_60 26 = true := by decide
theorem zubBin_ok_60_27 : checkZubBinI zubCert_60 zubP_60 27 = true := by decide
theorem zubBin_ok_60_28 : checkZubBinI zubCert_60 zubP_60 28 = true := by decide
theorem zubBin_ok_60_29 : checkZubBinI zubCert_60 zubP_60 29 = true := by decide
theorem zubBin_ok_60_30 : checkZubBinI zubCert_60 zubP_60 30 = true := by decide
theorem zubBin_ok_60_31 : checkZubBinI zubCert_60 zubP_60 31 = true := by decide

end HermiteSVP.Bkz.JointDZData60
