import Submission.BkzMath.JointDZData64CompactBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64Compact
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_5 : checkZubBinI zubCert_64 zubP_64 5 = true := by decide
theorem zubBin_ok_64_6 : checkZubBinI zubCert_64 zubP_64 6 = true := by decide
theorem zubBin_ok_64_7 : checkZubBinI zubCert_64 zubP_64 7 = true := by decide
theorem zubBin_ok_64_8 : checkZubBinI zubCert_64 zubP_64 8 = true := by decide
theorem zubBin_ok_64_9 : checkZubBinI zubCert_64 zubP_64 9 = true := by decide

end HermiteSVP.Bkz.JointDZData64Compact
