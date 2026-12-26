import Submission.BkzMath.ZubrilinaData39HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData39High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_39_7 : checkZubBinI zubCert_39 zubP_39 7 = true := by decide
theorem zubBin_ok_39_12 : checkZubBinI zubCert_39 zubP_39 12 = true := by decide
theorem zubBin_ok_39_17 : checkZubBinI zubCert_39 zubP_39 17 = true := by decide
theorem zubBin_ok_39_22 : checkZubBinI zubCert_39 zubP_39 22 = true := by decide
theorem zubBin_ok_39_27 : checkZubBinI zubCert_39 zubP_39 27 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData39High
