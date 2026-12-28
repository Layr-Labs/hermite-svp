import Submission.BkzMath.JointDZData47Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData47
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_47_5 : checkZubBinI zubCert_47 zubP_47 5 = true := by decide
theorem zubBin_ok_47_6 : checkZubBinI zubCert_47 zubP_47 6 = true := by decide
theorem zubBin_ok_47_7 : checkZubBinI zubCert_47 zubP_47 7 = true := by decide
theorem zubBin_ok_47_8 : checkZubBinI zubCert_47 zubP_47 8 = true := by decide
theorem zubBin_ok_47_9 : checkZubBinI zubCert_47 zubP_47 9 = true := by decide

end HermiteSVP.Bkz.JointDZData47
