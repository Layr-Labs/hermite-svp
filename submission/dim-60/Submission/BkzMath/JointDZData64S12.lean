import Submission.BkzMath.JointDZData64Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_60 : checkZubBinI zubCert_64 zubP_64 60 = true := by decide
theorem zubBin_ok_64_61 : checkZubBinI zubCert_64 zubP_64 61 = true := by decide
theorem zubBin_ok_64_62 : checkZubBinI zubCert_64 zubP_64 62 = true := by decide
theorem zubBin_ok_64_63 : checkZubBinI zubCert_64 zubP_64 63 = true := by decide
theorem zubBin_ok_64_64 : checkZubBinI zubCert_64 zubP_64 64 = true := by decide

end HermiteSVP.Bkz.JointDZData64
