import Submission.BkzMath.JointDZData55Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData55
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_55_5 : checkZubBinI zubCert_55 zubP_55 5 = true := by decide
theorem zubBin_ok_55_6 : checkZubBinI zubCert_55 zubP_55 6 = true := by decide
theorem zubBin_ok_55_7 : checkZubBinI zubCert_55 zubP_55 7 = true := by decide
theorem zubBin_ok_55_8 : checkZubBinI zubCert_55 zubP_55 8 = true := by decide
theorem zubBin_ok_55_9 : checkZubBinI zubCert_55 zubP_55 9 = true := by decide

end HermiteSVP.Bkz.JointDZData55
