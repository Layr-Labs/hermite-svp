import Submission.BkzMath.JointDZData47Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData47
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_47_40 : checkZubBinI zubCert_47 zubP_47 40 = true := by decide
theorem zubBin_ok_47_41 : checkZubBinI zubCert_47 zubP_47 41 = true := by decide
theorem zubBin_ok_47_42 : checkZubBinI zubCert_47 zubP_47 42 = true := by decide
theorem zubBin_ok_47_43 : checkZubBinI zubCert_47 zubP_47 43 = true := by decide
theorem zubBin_ok_47_44 : checkZubBinI zubCert_47 zubP_47 44 = true := by decide

end HermiteSVP.Bkz.JointDZData47
