import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_70 : checkZubBinI zubCert_56 zubP_56 70 = true := by decide
theorem zubBin_ok_56_71 : checkZubBinI zubCert_56 zubP_56 71 = true := by decide
theorem zubBin_ok_56_72 : checkZubBinI zubCert_56 zubP_56 72 = true := by decide
theorem zubBin_ok_56_73 : checkZubBinI zubCert_56 zubP_56 73 = true := by decide
theorem zubBin_ok_56_74 : checkZubBinI zubCert_56 zubP_56 74 = true := by decide

end HermiteSVP.Bkz.JointDZData56
