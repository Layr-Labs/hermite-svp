import Submission.BkzMath.ZubrilinaData50HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData50High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_50_7 : checkZubBinI zubCert_50 zubP_50 7 = true := by decide
theorem zubBin_ok_50_12 : checkZubBinI zubCert_50 zubP_50 12 = true := by decide
theorem zubBin_ok_50_17 : checkZubBinI zubCert_50 zubP_50 17 = true := by decide
theorem zubBin_ok_50_22 : checkZubBinI zubCert_50 zubP_50 22 = true := by decide
theorem zubBin_ok_50_27 : checkZubBinI zubCert_50 zubP_50 27 = true := by decide
theorem zubBin_ok_50_32 : checkZubBinI zubCert_50 zubP_50 32 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData50High
