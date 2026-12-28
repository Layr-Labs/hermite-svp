import Submission.BkzMath.JointDZData55Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData55
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_55_20 : checkZubBinI zubCert_55 zubP_55 20 = true := by decide
theorem zubBin_ok_55_21 : checkZubBinI zubCert_55 zubP_55 21 = true := by decide
theorem zubBin_ok_55_22 : checkZubBinI zubCert_55 zubP_55 22 = true := by decide
theorem zubBin_ok_55_23 : checkZubBinI zubCert_55 zubP_55 23 = true := by decide
theorem zubBin_ok_55_24 : checkZubBinI zubCert_55 zubP_55 24 = true := by decide

end HermiteSVP.Bkz.JointDZData55
