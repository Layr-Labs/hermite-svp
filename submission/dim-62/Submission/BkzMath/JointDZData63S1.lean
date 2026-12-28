import Submission.BkzMath.JointDZData63Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData63
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_63_5 : checkZubBinI zubCert_63 zubP_63 5 = true := by decide
theorem zubBin_ok_63_6 : checkZubBinI zubCert_63 zubP_63 6 = true := by decide
theorem zubBin_ok_63_7 : checkZubBinI zubCert_63 zubP_63 7 = true := by decide
theorem zubBin_ok_63_8 : checkZubBinI zubCert_63 zubP_63 8 = true := by decide
theorem zubBin_ok_63_9 : checkZubBinI zubCert_63 zubP_63 9 = true := by decide

end HermiteSVP.Bkz.JointDZData63
