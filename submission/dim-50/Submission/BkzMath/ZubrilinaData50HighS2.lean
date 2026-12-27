import Submission.BkzMath.ZubrilinaData50HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData50High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_50_4 : checkZubBinI zubCert_50 zubP_50 4 = true := by decide
theorem zubBin_ok_50_9 : checkZubBinI zubCert_50 zubP_50 9 = true := by decide
theorem zubBin_ok_50_14 : checkZubBinI zubCert_50 zubP_50 14 = true := by decide
theorem zubBin_ok_50_19 : checkZubBinI zubCert_50 zubP_50 19 = true := by decide
theorem zubBin_ok_50_24 : checkZubBinI zubCert_50 zubP_50 24 = true := by decide
theorem zubBin_ok_50_29 : checkZubBinI zubCert_50 zubP_50 29 = true := by decide
theorem zubBin_ok_50_34 : checkZubBinI zubCert_50 zubP_50 34 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData50High
