import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_45 : checkZubBinI zubCert_56 zubP_56 45 = true := by decide
theorem zubBin_ok_56_46 : checkZubBinI zubCert_56 zubP_56 46 = true := by decide
theorem zubBin_ok_56_47 : checkZubBinI zubCert_56 zubP_56 47 = true := by decide
theorem zubBin_ok_56_48 : checkZubBinI zubCert_56 zubP_56 48 = true := by decide
theorem zubBin_ok_56_49 : checkZubBinI zubCert_56 zubP_56 49 = true := by decide

end HermiteSVP.Bkz.JointDZData56
