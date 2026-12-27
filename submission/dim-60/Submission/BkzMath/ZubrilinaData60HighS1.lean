import Submission.BkzMath.ZubrilinaData60HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData60High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_60_3 : checkZubBinI zubCert_60 zubP_60 3 = true := by decide
theorem zubBin_ok_60_8 : checkZubBinI zubCert_60 zubP_60 8 = true := by decide
theorem zubBin_ok_60_13 : checkZubBinI zubCert_60 zubP_60 13 = true := by decide
theorem zubBin_ok_60_18 : checkZubBinI zubCert_60 zubP_60 18 = true := by decide
theorem zubBin_ok_60_23 : checkZubBinI zubCert_60 zubP_60 23 = true := by decide
theorem zubBin_ok_60_28 : checkZubBinI zubCert_60 zubP_60 28 = true := by decide
theorem zubBin_ok_60_33 : checkZubBinI zubCert_60 zubP_60 33 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData60High
