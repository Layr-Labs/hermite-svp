import Submission.BkzMath.ZubrilinaData54HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData54High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_54_7 : checkZubBinI zubCert_54 zubP_54 7 = true := by decide
theorem zubBin_ok_54_12 : checkZubBinI zubCert_54 zubP_54 12 = true := by decide
theorem zubBin_ok_54_17 : checkZubBinI zubCert_54 zubP_54 17 = true := by decide
theorem zubBin_ok_54_22 : checkZubBinI zubCert_54 zubP_54 22 = true := by decide
theorem zubBin_ok_54_27 : checkZubBinI zubCert_54 zubP_54 27 = true := by decide
theorem zubBin_ok_54_32 : checkZubBinI zubCert_54 zubP_54 32 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData54High
