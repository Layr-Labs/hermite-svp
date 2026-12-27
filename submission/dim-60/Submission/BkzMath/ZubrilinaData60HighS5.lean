import Submission.BkzMath.ZubrilinaData60HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData60High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_60_7 : checkZubBinI zubCert_60 zubP_60 7 = true := by decide
theorem zubBin_ok_60_12 : checkZubBinI zubCert_60 zubP_60 12 = true := by decide
theorem zubBin_ok_60_17 : checkZubBinI zubCert_60 zubP_60 17 = true := by decide
theorem zubBin_ok_60_22 : checkZubBinI zubCert_60 zubP_60 22 = true := by decide
theorem zubBin_ok_60_27 : checkZubBinI zubCert_60 zubP_60 27 = true := by decide
theorem zubBin_ok_60_32 : checkZubBinI zubCert_60 zubP_60 32 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData60High
