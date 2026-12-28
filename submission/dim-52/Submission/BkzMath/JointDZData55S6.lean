import Submission.BkzMath.JointDZData55Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData55
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_55_30 : checkZubBinI zubCert_55 zubP_55 30 = true := by decide
theorem zubBin_ok_55_31 : checkZubBinI zubCert_55 zubP_55 31 = true := by decide
theorem zubBin_ok_55_32 : checkZubBinI zubCert_55 zubP_55 32 = true := by decide
theorem zubBin_ok_55_33 : checkZubBinI zubCert_55 zubP_55 33 = true := by decide
theorem zubBin_ok_55_34 : checkZubBinI zubCert_55 zubP_55 34 = true := by decide

end HermiteSVP.Bkz.JointDZData55
