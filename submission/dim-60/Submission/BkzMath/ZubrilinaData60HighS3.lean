import Submission.BkzMath.ZubrilinaData60HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData60High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_60_5 : checkZubBinI zubCert_60 zubP_60 5 = true := by decide
theorem zubBin_ok_60_10 : checkZubBinI zubCert_60 zubP_60 10 = true := by decide
theorem zubBin_ok_60_15 : checkZubBinI zubCert_60 zubP_60 15 = true := by decide
theorem zubBin_ok_60_20 : checkZubBinI zubCert_60 zubP_60 20 = true := by decide
theorem zubBin_ok_60_25 : checkZubBinI zubCert_60 zubP_60 25 = true := by decide
theorem zubBin_ok_60_30 : checkZubBinI zubCert_60 zubP_60 30 = true := by decide
theorem zubBin_ok_60_35 : checkZubBinI zubCert_60 zubP_60 35 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData60High
