import Submission.BkzMath.JointDZData60Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData60
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_60_16 : checkZubBinI zubCert_60 zubP_60 16 = true := by decide
theorem zubBin_ok_60_17 : checkZubBinI zubCert_60 zubP_60 17 = true := by decide
theorem zubBin_ok_60_18 : checkZubBinI zubCert_60 zubP_60 18 = true := by decide
theorem zubBin_ok_60_19 : checkZubBinI zubCert_60 zubP_60 19 = true := by decide
theorem zubBin_ok_60_20 : checkZubBinI zubCert_60 zubP_60 20 = true := by decide
theorem zubBin_ok_60_21 : checkZubBinI zubCert_60 zubP_60 21 = true := by decide
theorem zubBin_ok_60_22 : checkZubBinI zubCert_60 zubP_60 22 = true := by decide
theorem zubBin_ok_60_23 : checkZubBinI zubCert_60 zubP_60 23 = true := by decide

end HermiteSVP.Bkz.JointDZData60
