import Submission.BkzMath.JointDZData64CompactBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64Compact
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_40 : checkZubBinI zubCert_64 zubP_64 40 = true := by decide
theorem zubBin_ok_64_41 : checkZubBinI zubCert_64 zubP_64 41 = true := by decide
theorem zubBin_ok_64_42 : checkZubBinI zubCert_64 zubP_64 42 = true := by decide
theorem zubBin_ok_64_43 : checkZubBinI zubCert_64 zubP_64 43 = true := by decide
theorem zubBin_ok_64_44 : checkZubBinI zubCert_64 zubP_64 44 = true := by decide

end HermiteSVP.Bkz.JointDZData64Compact
