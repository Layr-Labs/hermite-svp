import Submission.BkzMath.JointDZData64CompactBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64Compact
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_15 : checkZubBinI zubCert_64 zubP_64 15 = true := by decide
theorem zubBin_ok_64_16 : checkZubBinI zubCert_64 zubP_64 16 = true := by decide
theorem zubBin_ok_64_17 : checkZubBinI zubCert_64 zubP_64 17 = true := by decide
theorem zubBin_ok_64_18 : checkZubBinI zubCert_64 zubP_64 18 = true := by decide
theorem zubBin_ok_64_19 : checkZubBinI zubCert_64 zubP_64 19 = true := by decide

end HermiteSVP.Bkz.JointDZData64Compact
