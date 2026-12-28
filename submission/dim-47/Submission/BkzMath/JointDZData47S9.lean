import Submission.BkzMath.JointDZData47Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData47
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_47_45 : checkZubBinI zubCert_47 zubP_47 45 = true := by decide
theorem zubBin_ok_47_46 : checkZubBinI zubCert_47 zubP_47 46 = true := by decide
theorem zubBin_ok_47_47 : checkZubBinI zubCert_47 zubP_47 47 = true := by decide
theorem zubBin_ok_47_48 : checkZubBinI zubCert_47 zubP_47 48 = true := by decide
theorem zubBin_ok_47_49 : checkZubBinI zubCert_47 zubP_47 49 = true := by decide

end HermiteSVP.Bkz.JointDZData47
