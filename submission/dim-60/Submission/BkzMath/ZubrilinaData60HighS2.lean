import Submission.BkzMath.ZubrilinaData60HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData60High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_60_4 : checkZubBinI zubCert_60 zubP_60 4 = true := by decide
theorem zubBin_ok_60_9 : checkZubBinI zubCert_60 zubP_60 9 = true := by decide
theorem zubBin_ok_60_14 : checkZubBinI zubCert_60 zubP_60 14 = true := by decide
theorem zubBin_ok_60_19 : checkZubBinI zubCert_60 zubP_60 19 = true := by decide
theorem zubBin_ok_60_24 : checkZubBinI zubCert_60 zubP_60 24 = true := by decide
theorem zubBin_ok_60_29 : checkZubBinI zubCert_60 zubP_60 29 = true := by decide
theorem zubBin_ok_60_34 : checkZubBinI zubCert_60 zubP_60 34 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData60High
