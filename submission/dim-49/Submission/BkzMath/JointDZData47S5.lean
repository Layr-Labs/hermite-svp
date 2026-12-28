import Submission.BkzMath.JointDZData47Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData47
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_47_25 : checkZubBinI zubCert_47 zubP_47 25 = true := by decide
theorem zubBin_ok_47_26 : checkZubBinI zubCert_47 zubP_47 26 = true := by decide
theorem zubBin_ok_47_27 : checkZubBinI zubCert_47 zubP_47 27 = true := by decide
theorem zubBin_ok_47_28 : checkZubBinI zubCert_47 zubP_47 28 = true := by decide
theorem zubBin_ok_47_29 : checkZubBinI zubCert_47 zubP_47 29 = true := by decide

end HermiteSVP.Bkz.JointDZData47
