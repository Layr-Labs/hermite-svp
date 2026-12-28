import Submission.BkzMath.JointDZData64Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_65 : checkZubBinI zubCert_64 zubP_64 65 = true := by decide
theorem zubBin_ok_64_66 : checkZubBinI zubCert_64 zubP_64 66 = true := by decide
theorem zubBin_ok_64_67 : checkZubBinI zubCert_64 zubP_64 67 = true := by decide
theorem zubBin_ok_64_68 : checkZubBinI zubCert_64 zubP_64 68 = true := by decide
theorem zubBin_ok_64_69 : checkZubBinI zubCert_64 zubP_64 69 = true := by decide

end HermiteSVP.Bkz.JointDZData64
