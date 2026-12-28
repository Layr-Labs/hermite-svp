import Submission.BkzMath.JointDZData47Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData47
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_47_50 : checkZubBinI zubCert_47 zubP_47 50 = true := by decide
theorem zubBin_ok_47_51 : checkZubBinI zubCert_47 zubP_47 51 = true := by decide
theorem zubBin_ok_47_52 : checkZubBinI zubCert_47 zubP_47 52 = true := by decide
theorem zubBin_ok_47_53 : checkZubBinI zubCert_47 zubP_47 53 = true := by decide
theorem zubBin_ok_47_54 : checkZubBinI zubCert_47 zubP_47 54 = true := by decide

end HermiteSVP.Bkz.JointDZData47
