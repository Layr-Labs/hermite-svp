import Submission.BkzMath.JointDZData64Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_50 : checkZubBinI zubCert_64 zubP_64 50 = true := by decide
theorem zubBin_ok_64_51 : checkZubBinI zubCert_64 zubP_64 51 = true := by decide
theorem zubBin_ok_64_52 : checkZubBinI zubCert_64 zubP_64 52 = true := by decide
theorem zubBin_ok_64_53 : checkZubBinI zubCert_64 zubP_64 53 = true := by decide
theorem zubBin_ok_64_54 : checkZubBinI zubCert_64 zubP_64 54 = true := by decide

end HermiteSVP.Bkz.JointDZData64
