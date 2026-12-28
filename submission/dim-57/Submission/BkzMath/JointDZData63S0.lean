import Submission.BkzMath.JointDZData63Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData63
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem zubBin_ok_63_0 : checkZubBinI zubCert_63 zubP_63 0 = true := by decide
theorem zubBin_ok_63_1 : checkZubBinI zubCert_63 zubP_63 1 = true := by decide
theorem zubBin_ok_63_2 : checkZubBinI zubCert_63 zubP_63 2 = true := by decide
theorem zubBin_ok_63_3 : checkZubBinI zubCert_63 zubP_63 3 = true := by decide
theorem zubBin_ok_63_4 : checkZubBinI zubCert_63 zubP_63 4 = true := by decide

end HermiteSVP.Bkz.JointDZData63
