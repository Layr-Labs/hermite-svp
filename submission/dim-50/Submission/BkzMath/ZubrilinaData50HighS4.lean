import Submission.BkzMath.ZubrilinaData50HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData50High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_50_6 : checkZubBinI zubCert_50 zubP_50 6 = true := by decide
theorem zubBin_ok_50_11 : checkZubBinI zubCert_50 zubP_50 11 = true := by decide
theorem zubBin_ok_50_16 : checkZubBinI zubCert_50 zubP_50 16 = true := by decide
theorem zubBin_ok_50_21 : checkZubBinI zubCert_50 zubP_50 21 = true := by decide
theorem zubBin_ok_50_26 : checkZubBinI zubCert_50 zubP_50 26 = true := by decide
theorem zubBin_ok_50_31 : checkZubBinI zubCert_50 zubP_50 31 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData50High
