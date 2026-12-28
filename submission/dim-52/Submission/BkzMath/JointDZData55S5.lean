import Submission.BkzMath.JointDZData55Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData55
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_55_25 : checkZubBinI zubCert_55 zubP_55 25 = true := by decide
theorem zubBin_ok_55_26 : checkZubBinI zubCert_55 zubP_55 26 = true := by decide
theorem zubBin_ok_55_27 : checkZubBinI zubCert_55 zubP_55 27 = true := by decide
theorem zubBin_ok_55_28 : checkZubBinI zubCert_55 zubP_55 28 = true := by decide
theorem zubBin_ok_55_29 : checkZubBinI zubCert_55 zubP_55 29 = true := by decide

end HermiteSVP.Bkz.JointDZData55
