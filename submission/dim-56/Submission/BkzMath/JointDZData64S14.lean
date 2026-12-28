import Submission.BkzMath.JointDZData64Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_64_70 : checkZubBinI zubCert_64 zubP_64 70 = true := by decide
theorem zubBin_ok_64_71 : checkZubBinI zubCert_64 zubP_64 71 = true := by decide
theorem zubBin_ok_64_72 : checkZubBinI zubCert_64 zubP_64 72 = true := by decide
theorem zubBin_ok_64_73 : checkZubBinI zubCert_64 zubP_64 73 = true := by decide
theorem zubBin_ok_64_74 : checkZubBinI zubCert_64 zubP_64 74 = true := by decide

end HermiteSVP.Bkz.JointDZData64
