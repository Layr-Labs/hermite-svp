import Submission.BkzMath.ZubrilinaData50HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData50High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_50_5 : checkZubBinI zubCert_50 zubP_50 5 = true := by decide
theorem zubBin_ok_50_10 : checkZubBinI zubCert_50 zubP_50 10 = true := by decide
theorem zubBin_ok_50_15 : checkZubBinI zubCert_50 zubP_50 15 = true := by decide
theorem zubBin_ok_50_20 : checkZubBinI zubCert_50 zubP_50 20 = true := by decide
theorem zubBin_ok_50_25 : checkZubBinI zubCert_50 zubP_50 25 = true := by decide
theorem zubBin_ok_50_30 : checkZubBinI zubCert_50 zubP_50 30 = true := by decide
theorem zubBin_ok_50_35 : checkZubBinI zubCert_50 zubP_50 35 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData50High
