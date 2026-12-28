import Submission.BkzMath.JointDZData64CompactBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64Compact
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_20 : checkZubBinI zubCert_64 zubP_64 20 = true := by decide
theorem zubBin_ok_64_21 : checkZubBinI zubCert_64 zubP_64 21 = true := by decide
theorem zubBin_ok_64_22 : checkZubBinI zubCert_64 zubP_64 22 = true := by decide
theorem zubBin_ok_64_23 : checkZubBinI zubCert_64 zubP_64 23 = true := by decide
theorem zubBin_ok_64_24 : checkZubBinI zubCert_64 zubP_64 24 = true := by decide

end HermiteSVP.Bkz.JointDZData64Compact
