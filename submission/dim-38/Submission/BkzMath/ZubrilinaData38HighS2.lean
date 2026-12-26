import Submission.BkzMath.ZubrilinaData38HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData38High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_38_4 : checkZubBinI zubCert_38 zubP_38 4 = true := by decide
theorem zubBin_ok_38_9 : checkZubBinI zubCert_38 zubP_38 9 = true := by decide
theorem zubBin_ok_38_14 : checkZubBinI zubCert_38 zubP_38 14 = true := by decide
theorem zubBin_ok_38_19 : checkZubBinI zubCert_38 zubP_38 19 = true := by decide
theorem zubBin_ok_38_24 : checkZubBinI zubCert_38 zubP_38 24 = true := by decide
theorem zubBin_ok_38_29 : checkZubBinI zubCert_38 zubP_38 29 = true := by decide
theorem zubBin_ok_38_34 : checkZubBinI zubCert_38 zubP_38 34 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData38High
