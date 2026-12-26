import Submission.BkzMath.ZubrilinaData44HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData44High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_44_3 : checkZubBinI zubCert_44 zubP_44 3 = true := by decide
theorem zubBin_ok_44_8 : checkZubBinI zubCert_44 zubP_44 8 = true := by decide
theorem zubBin_ok_44_13 : checkZubBinI zubCert_44 zubP_44 13 = true := by decide
theorem zubBin_ok_44_18 : checkZubBinI zubCert_44 zubP_44 18 = true := by decide
theorem zubBin_ok_44_23 : checkZubBinI zubCert_44 zubP_44 23 = true := by decide
theorem zubBin_ok_44_28 : checkZubBinI zubCert_44 zubP_44 28 = true := by decide
theorem zubBin_ok_44_33 : checkZubBinI zubCert_44 zubP_44 33 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData44High
