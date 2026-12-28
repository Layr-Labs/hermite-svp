import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_110 : checkZubBinI zubCert_56 zubP_56 110 = true := by decide
theorem zubBin_ok_56_111 : checkZubBinI zubCert_56 zubP_56 111 = true := by decide
theorem zubBin_ok_56_112 : checkZubBinI zubCert_56 zubP_56 112 = true := by decide
theorem zubBin_ok_56_113 : checkZubBinI zubCert_56 zubP_56 113 = true := by decide
theorem zubBin_ok_56_114 : checkZubBinI zubCert_56 zubP_56 114 = true := by decide

end HermiteSVP.Bkz.JointDZData56
