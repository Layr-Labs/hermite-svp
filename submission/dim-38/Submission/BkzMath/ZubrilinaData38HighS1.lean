import Submission.BkzMath.ZubrilinaData38HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData38High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_38_3 : checkZubBinI zubCert_38 zubP_38 3 = true := by decide
theorem zubBin_ok_38_8 : checkZubBinI zubCert_38 zubP_38 8 = true := by decide
theorem zubBin_ok_38_13 : checkZubBinI zubCert_38 zubP_38 13 = true := by decide
theorem zubBin_ok_38_18 : checkZubBinI zubCert_38 zubP_38 18 = true := by decide
theorem zubBin_ok_38_23 : checkZubBinI zubCert_38 zubP_38 23 = true := by decide
theorem zubBin_ok_38_28 : checkZubBinI zubCert_38 zubP_38 28 = true := by decide
theorem zubBin_ok_38_33 : checkZubBinI zubCert_38 zubP_38 33 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData38High
