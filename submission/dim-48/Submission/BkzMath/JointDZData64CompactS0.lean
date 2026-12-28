import Submission.BkzMath.JointDZData64CompactBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64Compact
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_0 : checkZubBinI zubCert_64 zubP_64 0 = true := by decide
theorem zubBin_ok_64_1 : checkZubBinI zubCert_64 zubP_64 1 = true := by decide
theorem zubBin_ok_64_2 : checkZubBinI zubCert_64 zubP_64 2 = true := by decide
theorem zubBin_ok_64_3 : checkZubBinI zubCert_64 zubP_64 3 = true := by decide
theorem zubBin_ok_64_4 : checkZubBinI zubCert_64 zubP_64 4 = true := by decide

end HermiteSVP.Bkz.JointDZData64Compact
