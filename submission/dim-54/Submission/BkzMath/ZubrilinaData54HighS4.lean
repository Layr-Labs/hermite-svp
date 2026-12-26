import Submission.BkzMath.ZubrilinaData54HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData54High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_54_6 : checkZubBinI zubCert_54 zubP_54 6 = true := by decide
theorem zubBin_ok_54_11 : checkZubBinI zubCert_54 zubP_54 11 = true := by decide
theorem zubBin_ok_54_16 : checkZubBinI zubCert_54 zubP_54 16 = true := by decide
theorem zubBin_ok_54_21 : checkZubBinI zubCert_54 zubP_54 21 = true := by decide
theorem zubBin_ok_54_26 : checkZubBinI zubCert_54 zubP_54 26 = true := by decide
theorem zubBin_ok_54_31 : checkZubBinI zubCert_54 zubP_54 31 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData54High
