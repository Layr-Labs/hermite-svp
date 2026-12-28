import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_56_60 : checkZubBinI zubCert_56 zubP_56 60 = true := by decide
theorem zubBin_ok_56_61 : checkZubBinI zubCert_56 zubP_56 61 = true := by decide
theorem zubBin_ok_56_62 : checkZubBinI zubCert_56 zubP_56 62 = true := by decide
theorem zubBin_ok_56_63 : checkZubBinI zubCert_56 zubP_56 63 = true := by decide
theorem zubBin_ok_56_64 : checkZubBinI zubCert_56 zubP_56 64 = true := by decide

end HermiteSVP.Bkz.JointDZData56
