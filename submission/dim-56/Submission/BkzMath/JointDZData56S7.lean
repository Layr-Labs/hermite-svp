import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_35 : checkZubBinI zubCert_56 zubP_56 35 = true := by decide
theorem zubBin_ok_56_36 : checkZubBinI zubCert_56 zubP_56 36 = true := by decide
theorem zubBin_ok_56_37 : checkZubBinI zubCert_56 zubP_56 37 = true := by decide
theorem zubBin_ok_56_38 : checkZubBinI zubCert_56 zubP_56 38 = true := by decide
theorem zubBin_ok_56_39 : checkZubBinI zubCert_56 zubP_56 39 = true := by decide

end HermiteSVP.Bkz.JointDZData56
