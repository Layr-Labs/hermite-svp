import Submission.BkzMath.JointDZData47Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData47
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_47_0 : checkZubBinI zubCert_47 zubP_47 0 = true := by decide
theorem zubBin_ok_47_1 : checkZubBinI zubCert_47 zubP_47 1 = true := by decide
theorem zubBin_ok_47_2 : checkZubBinI zubCert_47 zubP_47 2 = true := by decide
theorem zubBin_ok_47_3 : checkZubBinI zubCert_47 zubP_47 3 = true := by decide
theorem zubBin_ok_47_4 : checkZubBinI zubCert_47 zubP_47 4 = true := by decide

end HermiteSVP.Bkz.JointDZData47
