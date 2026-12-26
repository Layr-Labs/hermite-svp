import Submission.BkzMath.ZubrilinaData54HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData54High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_54_3 : checkZubBinI zubCert_54 zubP_54 3 = true := by decide
theorem zubBin_ok_54_8 : checkZubBinI zubCert_54 zubP_54 8 = true := by decide
theorem zubBin_ok_54_13 : checkZubBinI zubCert_54 zubP_54 13 = true := by decide
theorem zubBin_ok_54_18 : checkZubBinI zubCert_54 zubP_54 18 = true := by decide
theorem zubBin_ok_54_23 : checkZubBinI zubCert_54 zubP_54 23 = true := by decide
theorem zubBin_ok_54_28 : checkZubBinI zubCert_54 zubP_54 28 = true := by decide
theorem zubBin_ok_54_33 : checkZubBinI zubCert_54 zubP_54 33 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData54High
