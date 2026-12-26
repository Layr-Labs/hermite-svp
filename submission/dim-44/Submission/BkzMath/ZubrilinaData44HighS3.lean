import Submission.BkzMath.ZubrilinaData44HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData44High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_44_5 : checkZubBinI zubCert_44 zubP_44 5 = true := by decide
theorem zubBin_ok_44_10 : checkZubBinI zubCert_44 zubP_44 10 = true := by decide
theorem zubBin_ok_44_15 : checkZubBinI zubCert_44 zubP_44 15 = true := by decide
theorem zubBin_ok_44_20 : checkZubBinI zubCert_44 zubP_44 20 = true := by decide
theorem zubBin_ok_44_25 : checkZubBinI zubCert_44 zubP_44 25 = true := by decide
theorem zubBin_ok_44_30 : checkZubBinI zubCert_44 zubP_44 30 = true := by decide
theorem zubBin_ok_44_35 : checkZubBinI zubCert_44 zubP_44 35 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData44High
