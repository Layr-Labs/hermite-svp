import Submission.BkzMath.JointDZData64CompactBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64Compact
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_25 : checkZubBinI zubCert_64 zubP_64 25 = true := by decide
theorem zubBin_ok_64_26 : checkZubBinI zubCert_64 zubP_64 26 = true := by decide
theorem zubBin_ok_64_27 : checkZubBinI zubCert_64 zubP_64 27 = true := by decide
theorem zubBin_ok_64_28 : checkZubBinI zubCert_64 zubP_64 28 = true := by decide
theorem zubBin_ok_64_29 : checkZubBinI zubCert_64 zubP_64 29 = true := by decide

end HermiteSVP.Bkz.JointDZData64Compact
