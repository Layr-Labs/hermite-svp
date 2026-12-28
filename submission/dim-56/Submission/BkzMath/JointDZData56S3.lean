import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_15 : checkZubBinI zubCert_56 zubP_56 15 = true := by decide
theorem zubBin_ok_56_16 : checkZubBinI zubCert_56 zubP_56 16 = true := by decide
theorem zubBin_ok_56_17 : checkZubBinI zubCert_56 zubP_56 17 = true := by decide
theorem zubBin_ok_56_18 : checkZubBinI zubCert_56 zubP_56 18 = true := by decide
theorem zubBin_ok_56_19 : checkZubBinI zubCert_56 zubP_56 19 = true := by decide

end HermiteSVP.Bkz.JointDZData56
