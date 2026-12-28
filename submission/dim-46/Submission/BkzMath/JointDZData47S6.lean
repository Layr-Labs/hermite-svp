import Submission.BkzMath.JointDZData47Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData47
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_47_30 : checkZubBinI zubCert_47 zubP_47 30 = true := by decide
theorem zubBin_ok_47_31 : checkZubBinI zubCert_47 zubP_47 31 = true := by decide
theorem zubBin_ok_47_32 : checkZubBinI zubCert_47 zubP_47 32 = true := by decide
theorem zubBin_ok_47_33 : checkZubBinI zubCert_47 zubP_47 33 = true := by decide
theorem zubBin_ok_47_34 : checkZubBinI zubCert_47 zubP_47 34 = true := by decide

end HermiteSVP.Bkz.JointDZData47
