import Submission.BkzMath.JointDZData64Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_55 : checkZubBinI zubCert_64 zubP_64 55 = true := by decide
theorem zubBin_ok_64_56 : checkZubBinI zubCert_64 zubP_64 56 = true := by decide
theorem zubBin_ok_64_57 : checkZubBinI zubCert_64 zubP_64 57 = true := by decide
theorem zubBin_ok_64_58 : checkZubBinI zubCert_64 zubP_64 58 = true := by decide
theorem zubBin_ok_64_59 : checkZubBinI zubCert_64 zubP_64 59 = true := by decide

end HermiteSVP.Bkz.JointDZData64
