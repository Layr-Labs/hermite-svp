import Submission.BkzMath.ZubrilinaData54HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData54High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_54_5 : checkZubBinI zubCert_54 zubP_54 5 = true := by decide
theorem zubBin_ok_54_10 : checkZubBinI zubCert_54 zubP_54 10 = true := by decide
theorem zubBin_ok_54_15 : checkZubBinI zubCert_54 zubP_54 15 = true := by decide
theorem zubBin_ok_54_20 : checkZubBinI zubCert_54 zubP_54 20 = true := by decide
theorem zubBin_ok_54_25 : checkZubBinI zubCert_54 zubP_54 25 = true := by decide
theorem zubBin_ok_54_30 : checkZubBinI zubCert_54 zubP_54 30 = true := by decide
theorem zubBin_ok_54_35 : checkZubBinI zubCert_54 zubP_54 35 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData54High
