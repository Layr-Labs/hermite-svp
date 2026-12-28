import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_65 : checkZubBinI zubCert_56 zubP_56 65 = true := by decide
theorem zubBin_ok_56_66 : checkZubBinI zubCert_56 zubP_56 66 = true := by decide
theorem zubBin_ok_56_67 : checkZubBinI zubCert_56 zubP_56 67 = true := by decide
theorem zubBin_ok_56_68 : checkZubBinI zubCert_56 zubP_56 68 = true := by decide
theorem zubBin_ok_56_69 : checkZubBinI zubCert_56 zubP_56 69 = true := by decide

end HermiteSVP.Bkz.JointDZData56
