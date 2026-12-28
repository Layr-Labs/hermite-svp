import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_90 : checkZubBinI zubCert_56 zubP_56 90 = true := by decide
theorem zubBin_ok_56_91 : checkZubBinI zubCert_56 zubP_56 91 = true := by decide
theorem zubBin_ok_56_92 : checkZubBinI zubCert_56 zubP_56 92 = true := by decide
theorem zubBin_ok_56_93 : checkZubBinI zubCert_56 zubP_56 93 = true := by decide
theorem zubBin_ok_56_94 : checkZubBinI zubCert_56 zubP_56 94 = true := by decide

end HermiteSVP.Bkz.JointDZData56
