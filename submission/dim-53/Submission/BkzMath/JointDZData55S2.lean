import Submission.BkzMath.JointDZData55Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData55
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_55_10 : checkZubBinI zubCert_55 zubP_55 10 = true := by decide
theorem zubBin_ok_55_11 : checkZubBinI zubCert_55 zubP_55 11 = true := by decide
theorem zubBin_ok_55_12 : checkZubBinI zubCert_55 zubP_55 12 = true := by decide
theorem zubBin_ok_55_13 : checkZubBinI zubCert_55 zubP_55 13 = true := by decide
theorem zubBin_ok_55_14 : checkZubBinI zubCert_55 zubP_55 14 = true := by decide

end HermiteSVP.Bkz.JointDZData55
