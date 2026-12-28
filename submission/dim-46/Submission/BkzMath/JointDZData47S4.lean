import Submission.BkzMath.JointDZData47Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData47
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_47_20 : checkZubBinI zubCert_47 zubP_47 20 = true := by decide
theorem zubBin_ok_47_21 : checkZubBinI zubCert_47 zubP_47 21 = true := by decide
theorem zubBin_ok_47_22 : checkZubBinI zubCert_47 zubP_47 22 = true := by decide
theorem zubBin_ok_47_23 : checkZubBinI zubCert_47 zubP_47 23 = true := by decide
theorem zubBin_ok_47_24 : checkZubBinI zubCert_47 zubP_47 24 = true := by decide

end HermiteSVP.Bkz.JointDZData47
