import Submission.BkzMath.ZubrilinaData42HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData42High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_42_7 : checkZubBinI zubCert_42 zubP_42 7 = true := by decide
theorem zubBin_ok_42_12 : checkZubBinI zubCert_42 zubP_42 12 = true := by decide
theorem zubBin_ok_42_17 : checkZubBinI zubCert_42 zubP_42 17 = true := by decide
theorem zubBin_ok_42_22 : checkZubBinI zubCert_42 zubP_42 22 = true := by decide
theorem zubBin_ok_42_27 : checkZubBinI zubCert_42 zubP_42 27 = true := by decide
theorem zubBin_ok_42_32 : checkZubBinI zubCert_42 zubP_42 32 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData42High
