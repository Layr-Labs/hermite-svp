import Submission.BkzMath.JointDZData47Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData47
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_47_10 : checkZubBinI zubCert_47 zubP_47 10 = true := by decide
theorem zubBin_ok_47_11 : checkZubBinI zubCert_47 zubP_47 11 = true := by decide
theorem zubBin_ok_47_12 : checkZubBinI zubCert_47 zubP_47 12 = true := by decide
theorem zubBin_ok_47_13 : checkZubBinI zubCert_47 zubP_47 13 = true := by decide
theorem zubBin_ok_47_14 : checkZubBinI zubCert_47 zubP_47 14 = true := by decide

end HermiteSVP.Bkz.JointDZData47
