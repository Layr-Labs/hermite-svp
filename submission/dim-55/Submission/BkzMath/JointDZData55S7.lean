import Submission.BkzMath.JointDZData55Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData55
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_55_35 : checkZubBinI zubCert_55 zubP_55 35 = true := by decide
theorem zubBin_ok_55_36 : checkZubBinI zubCert_55 zubP_55 36 = true := by decide
theorem zubBin_ok_55_37 : checkZubBinI zubCert_55 zubP_55 37 = true := by decide
theorem zubBin_ok_55_38 : checkZubBinI zubCert_55 zubP_55 38 = true := by decide

end HermiteSVP.Bkz.JointDZData55
