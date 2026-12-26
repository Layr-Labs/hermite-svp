import Submission.BkzMath.ZubrilinaData54HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData54High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_54_4 : checkZubBinI zubCert_54 zubP_54 4 = true := by decide
theorem zubBin_ok_54_9 : checkZubBinI zubCert_54 zubP_54 9 = true := by decide
theorem zubBin_ok_54_14 : checkZubBinI zubCert_54 zubP_54 14 = true := by decide
theorem zubBin_ok_54_19 : checkZubBinI zubCert_54 zubP_54 19 = true := by decide
theorem zubBin_ok_54_24 : checkZubBinI zubCert_54 zubP_54 24 = true := by decide
theorem zubBin_ok_54_29 : checkZubBinI zubCert_54 zubP_54 29 = true := by decide
theorem zubBin_ok_54_34 : checkZubBinI zubCert_54 zubP_54 34 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData54High
