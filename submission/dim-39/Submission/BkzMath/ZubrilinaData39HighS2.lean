import Submission.BkzMath.ZubrilinaData39HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData39High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_39_4 : checkZubBinI zubCert_39 zubP_39 4 = true := by decide
theorem zubBin_ok_39_9 : checkZubBinI zubCert_39 zubP_39 9 = true := by decide
theorem zubBin_ok_39_14 : checkZubBinI zubCert_39 zubP_39 14 = true := by decide
theorem zubBin_ok_39_19 : checkZubBinI zubCert_39 zubP_39 19 = true := by decide
theorem zubBin_ok_39_24 : checkZubBinI zubCert_39 zubP_39 24 = true := by decide
theorem zubBin_ok_39_29 : checkZubBinI zubCert_39 zubP_39 29 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData39High
