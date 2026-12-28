import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_95 : checkZubBinI zubCert_56 zubP_56 95 = true := by decide
theorem zubBin_ok_56_96 : checkZubBinI zubCert_56 zubP_56 96 = true := by decide
theorem zubBin_ok_56_97 : checkZubBinI zubCert_56 zubP_56 97 = true := by decide
theorem zubBin_ok_56_98 : checkZubBinI zubCert_56 zubP_56 98 = true := by decide
theorem zubBin_ok_56_99 : checkZubBinI zubCert_56 zubP_56 99 = true := by decide

end HermiteSVP.Bkz.JointDZData56
