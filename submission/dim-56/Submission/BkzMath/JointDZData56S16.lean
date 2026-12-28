import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_80 : checkZubBinI zubCert_56 zubP_56 80 = true := by decide
theorem zubBin_ok_56_81 : checkZubBinI zubCert_56 zubP_56 81 = true := by decide
theorem zubBin_ok_56_82 : checkZubBinI zubCert_56 zubP_56 82 = true := by decide
theorem zubBin_ok_56_83 : checkZubBinI zubCert_56 zubP_56 83 = true := by decide
theorem zubBin_ok_56_84 : checkZubBinI zubCert_56 zubP_56 84 = true := by decide

end HermiteSVP.Bkz.JointDZData56
