import Submission.BkzMath.JointDZData55Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData55
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_55_15 : checkZubBinI zubCert_55 zubP_55 15 = true := by decide
theorem zubBin_ok_55_16 : checkZubBinI zubCert_55 zubP_55 16 = true := by decide
theorem zubBin_ok_55_17 : checkZubBinI zubCert_55 zubP_55 17 = true := by decide
theorem zubBin_ok_55_18 : checkZubBinI zubCert_55 zubP_55 18 = true := by decide
theorem zubBin_ok_55_19 : checkZubBinI zubCert_55 zubP_55 19 = true := by decide

end HermiteSVP.Bkz.JointDZData55
