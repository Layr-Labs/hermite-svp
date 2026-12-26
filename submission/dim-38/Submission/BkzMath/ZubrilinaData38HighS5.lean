import Submission.BkzMath.ZubrilinaData38HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData38High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_38_7 : checkZubBinI zubCert_38 zubP_38 7 = true := by decide
theorem zubBin_ok_38_12 : checkZubBinI zubCert_38 zubP_38 12 = true := by decide
theorem zubBin_ok_38_17 : checkZubBinI zubCert_38 zubP_38 17 = true := by decide
theorem zubBin_ok_38_22 : checkZubBinI zubCert_38 zubP_38 22 = true := by decide
theorem zubBin_ok_38_27 : checkZubBinI zubCert_38 zubP_38 27 = true := by decide
theorem zubBin_ok_38_32 : checkZubBinI zubCert_38 zubP_38 32 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData38High
