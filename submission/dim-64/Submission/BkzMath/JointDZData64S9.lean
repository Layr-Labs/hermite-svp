import Submission.BkzMath.JointDZData64Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_45 : checkZubBinI zubCert_64 zubP_64 45 = true := by decide
theorem zubBin_ok_64_46 : checkZubBinI zubCert_64 zubP_64 46 = true := by decide
theorem zubBin_ok_64_47 : checkZubBinI zubCert_64 zubP_64 47 = true := by decide
theorem zubBin_ok_64_48 : checkZubBinI zubCert_64 zubP_64 48 = true := by decide
theorem zubBin_ok_64_49 : checkZubBinI zubCert_64 zubP_64 49 = true := by decide

end HermiteSVP.Bkz.JointDZData64
