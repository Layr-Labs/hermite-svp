import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_100 : checkZubBinI zubCert_56 zubP_56 100 = true := by decide
theorem zubBin_ok_56_101 : checkZubBinI zubCert_56 zubP_56 101 = true := by decide
theorem zubBin_ok_56_102 : checkZubBinI zubCert_56 zubP_56 102 = true := by decide
theorem zubBin_ok_56_103 : checkZubBinI zubCert_56 zubP_56 103 = true := by decide
theorem zubBin_ok_56_104 : checkZubBinI zubCert_56 zubP_56 104 = true := by decide

end HermiteSVP.Bkz.JointDZData56
