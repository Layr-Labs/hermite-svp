import Submission.BkzMath.ZubrilinaData44HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData44High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_44_6 : checkZubBinI zubCert_44 zubP_44 6 = true := by decide
theorem zubBin_ok_44_11 : checkZubBinI zubCert_44 zubP_44 11 = true := by decide
theorem zubBin_ok_44_16 : checkZubBinI zubCert_44 zubP_44 16 = true := by decide
theorem zubBin_ok_44_21 : checkZubBinI zubCert_44 zubP_44 21 = true := by decide
theorem zubBin_ok_44_26 : checkZubBinI zubCert_44 zubP_44 26 = true := by decide
theorem zubBin_ok_44_31 : checkZubBinI zubCert_44 zubP_44 31 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData44High
