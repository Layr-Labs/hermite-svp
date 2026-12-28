import Submission.BkzMath.JointDZData64CompactBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64Compact
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_35 : checkZubBinI zubCert_64 zubP_64 35 = true := by decide
theorem zubBin_ok_64_36 : checkZubBinI zubCert_64 zubP_64 36 = true := by decide
theorem zubBin_ok_64_37 : checkZubBinI zubCert_64 zubP_64 37 = true := by decide
theorem zubBin_ok_64_38 : checkZubBinI zubCert_64 zubP_64 38 = true := by decide
theorem zubBin_ok_64_39 : checkZubBinI zubCert_64 zubP_64 39 = true := by decide

end HermiteSVP.Bkz.JointDZData64Compact
