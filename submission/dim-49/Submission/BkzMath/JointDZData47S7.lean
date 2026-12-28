import Submission.BkzMath.JointDZData47Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData47
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_47_35 : checkZubBinI zubCert_47 zubP_47 35 = true := by decide
theorem zubBin_ok_47_36 : checkZubBinI zubCert_47 zubP_47 36 = true := by decide
theorem zubBin_ok_47_37 : checkZubBinI zubCert_47 zubP_47 37 = true := by decide
theorem zubBin_ok_47_38 : checkZubBinI zubCert_47 zubP_47 38 = true := by decide
theorem zubBin_ok_47_39 : checkZubBinI zubCert_47 zubP_47 39 = true := by decide

end HermiteSVP.Bkz.JointDZData47
