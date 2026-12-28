import Submission.BkzMath.JointDZData55Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData55
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_55_0 : checkZubBinI zubCert_55 zubP_55 0 = true := by decide
theorem zubBin_ok_55_1 : checkZubBinI zubCert_55 zubP_55 1 = true := by decide
theorem zubBin_ok_55_2 : checkZubBinI zubCert_55 zubP_55 2 = true := by decide
theorem zubBin_ok_55_3 : checkZubBinI zubCert_55 zubP_55 3 = true := by decide
theorem zubBin_ok_55_4 : checkZubBinI zubCert_55 zubP_55 4 = true := by decide

end HermiteSVP.Bkz.JointDZData55
