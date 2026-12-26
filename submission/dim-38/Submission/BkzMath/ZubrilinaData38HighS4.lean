import Submission.BkzMath.ZubrilinaData38HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData38High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_38_6 : checkZubBinI zubCert_38 zubP_38 6 = true := by decide
theorem zubBin_ok_38_11 : checkZubBinI zubCert_38 zubP_38 11 = true := by decide
theorem zubBin_ok_38_16 : checkZubBinI zubCert_38 zubP_38 16 = true := by decide
theorem zubBin_ok_38_21 : checkZubBinI zubCert_38 zubP_38 21 = true := by decide
theorem zubBin_ok_38_26 : checkZubBinI zubCert_38 zubP_38 26 = true := by decide
theorem zubBin_ok_38_31 : checkZubBinI zubCert_38 zubP_38 31 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData38High
