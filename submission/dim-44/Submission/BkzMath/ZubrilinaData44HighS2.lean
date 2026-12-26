import Submission.BkzMath.ZubrilinaData44HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData44High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_44_4 : checkZubBinI zubCert_44 zubP_44 4 = true := by decide
theorem zubBin_ok_44_9 : checkZubBinI zubCert_44 zubP_44 9 = true := by decide
theorem zubBin_ok_44_14 : checkZubBinI zubCert_44 zubP_44 14 = true := by decide
theorem zubBin_ok_44_19 : checkZubBinI zubCert_44 zubP_44 19 = true := by decide
theorem zubBin_ok_44_24 : checkZubBinI zubCert_44 zubP_44 24 = true := by decide
theorem zubBin_ok_44_29 : checkZubBinI zubCert_44 zubP_44 29 = true := by decide
theorem zubBin_ok_44_34 : checkZubBinI zubCert_44 zubP_44 34 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData44High
