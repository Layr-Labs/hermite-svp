import Submission.BkzMath.ZubrilinaData39HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData39High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_39_5 : checkZubBinI zubCert_39 zubP_39 5 = true := by decide
theorem zubBin_ok_39_10 : checkZubBinI zubCert_39 zubP_39 10 = true := by decide
theorem zubBin_ok_39_15 : checkZubBinI zubCert_39 zubP_39 15 = true := by decide
theorem zubBin_ok_39_20 : checkZubBinI zubCert_39 zubP_39 20 = true := by decide
theorem zubBin_ok_39_25 : checkZubBinI zubCert_39 zubP_39 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData39High
