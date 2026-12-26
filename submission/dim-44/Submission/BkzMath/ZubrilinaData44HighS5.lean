import Submission.BkzMath.ZubrilinaData44HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData44High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_44_7 : checkZubBinI zubCert_44 zubP_44 7 = true := by decide
theorem zubBin_ok_44_12 : checkZubBinI zubCert_44 zubP_44 12 = true := by decide
theorem zubBin_ok_44_17 : checkZubBinI zubCert_44 zubP_44 17 = true := by decide
theorem zubBin_ok_44_22 : checkZubBinI zubCert_44 zubP_44 22 = true := by decide
theorem zubBin_ok_44_27 : checkZubBinI zubCert_44 zubP_44 27 = true := by decide
theorem zubBin_ok_44_32 : checkZubBinI zubCert_44 zubP_44 32 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData44High
