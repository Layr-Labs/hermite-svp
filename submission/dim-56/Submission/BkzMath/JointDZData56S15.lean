import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_75 : checkZubBinI zubCert_56 zubP_56 75 = true := by decide
theorem zubBin_ok_56_76 : checkZubBinI zubCert_56 zubP_56 76 = true := by decide
theorem zubBin_ok_56_77 : checkZubBinI zubCert_56 zubP_56 77 = true := by decide
theorem zubBin_ok_56_78 : checkZubBinI zubCert_56 zubP_56 78 = true := by decide
theorem zubBin_ok_56_79 : checkZubBinI zubCert_56 zubP_56 79 = true := by decide

end HermiteSVP.Bkz.JointDZData56
