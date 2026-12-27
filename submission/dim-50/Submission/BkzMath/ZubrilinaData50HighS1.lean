import Submission.BkzMath.ZubrilinaData50HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData50High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_50_3 : checkZubBinI zubCert_50 zubP_50 3 = true := by decide
theorem zubBin_ok_50_8 : checkZubBinI zubCert_50 zubP_50 8 = true := by decide
theorem zubBin_ok_50_13 : checkZubBinI zubCert_50 zubP_50 13 = true := by decide
theorem zubBin_ok_50_18 : checkZubBinI zubCert_50 zubP_50 18 = true := by decide
theorem zubBin_ok_50_23 : checkZubBinI zubCert_50 zubP_50 23 = true := by decide
theorem zubBin_ok_50_28 : checkZubBinI zubCert_50 zubP_50 28 = true := by decide
theorem zubBin_ok_50_33 : checkZubBinI zubCert_50 zubP_50 33 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData50High
