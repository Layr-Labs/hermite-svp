import Submission.BkzMath.ZubrilinaData38HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData38High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_38_5 : checkZubBinI zubCert_38 zubP_38 5 = true := by decide
theorem zubBin_ok_38_10 : checkZubBinI zubCert_38 zubP_38 10 = true := by decide
theorem zubBin_ok_38_15 : checkZubBinI zubCert_38 zubP_38 15 = true := by decide
theorem zubBin_ok_38_20 : checkZubBinI zubCert_38 zubP_38 20 = true := by decide
theorem zubBin_ok_38_25 : checkZubBinI zubCert_38 zubP_38 25 = true := by decide
theorem zubBin_ok_38_30 : checkZubBinI zubCert_38 zubP_38 30 = true := by decide
theorem zubBin_ok_38_35 : checkZubBinI zubCert_38 zubP_38 35 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData38High
