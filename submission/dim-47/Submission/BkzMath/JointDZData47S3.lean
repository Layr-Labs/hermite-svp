import Submission.BkzMath.JointDZData47Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData47
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_47_15 : checkZubBinI zubCert_47 zubP_47 15 = true := by decide
theorem zubBin_ok_47_16 : checkZubBinI zubCert_47 zubP_47 16 = true := by decide
theorem zubBin_ok_47_17 : checkZubBinI zubCert_47 zubP_47 17 = true := by decide
theorem zubBin_ok_47_18 : checkZubBinI zubCert_47 zubP_47 18 = true := by decide
theorem zubBin_ok_47_19 : checkZubBinI zubCert_47 zubP_47 19 = true := by decide

end HermiteSVP.Bkz.JointDZData47
