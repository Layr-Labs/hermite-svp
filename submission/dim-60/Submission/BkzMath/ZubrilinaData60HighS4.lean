import Submission.BkzMath.ZubrilinaData60HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData60High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_60_6 : checkZubBinI zubCert_60 zubP_60 6 = true := by decide
theorem zubBin_ok_60_11 : checkZubBinI zubCert_60 zubP_60 11 = true := by decide
theorem zubBin_ok_60_16 : checkZubBinI zubCert_60 zubP_60 16 = true := by decide
theorem zubBin_ok_60_21 : checkZubBinI zubCert_60 zubP_60 21 = true := by decide
theorem zubBin_ok_60_26 : checkZubBinI zubCert_60 zubP_60 26 = true := by decide
theorem zubBin_ok_60_31 : checkZubBinI zubCert_60 zubP_60 31 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData60High
