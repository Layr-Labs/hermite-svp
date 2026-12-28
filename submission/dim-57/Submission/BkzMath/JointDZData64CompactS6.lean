import Submission.BkzMath.JointDZData64CompactBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64Compact
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_30 : checkZubBinI zubCert_64 zubP_64 30 = true := by decide
theorem zubBin_ok_64_31 : checkZubBinI zubCert_64 zubP_64 31 = true := by decide
theorem zubBin_ok_64_32 : checkZubBinI zubCert_64 zubP_64 32 = true := by decide
theorem zubBin_ok_64_33 : checkZubBinI zubCert_64 zubP_64 33 = true := by decide
theorem zubBin_ok_64_34 : checkZubBinI zubCert_64 zubP_64 34 = true := by decide

end HermiteSVP.Bkz.JointDZData64Compact
