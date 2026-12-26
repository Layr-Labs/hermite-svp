import Submission.BkzMath.ZubrilinaData39HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData39High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_39_6 : checkZubBinI zubCert_39 zubP_39 6 = true := by decide
theorem zubBin_ok_39_11 : checkZubBinI zubCert_39 zubP_39 11 = true := by decide
theorem zubBin_ok_39_16 : checkZubBinI zubCert_39 zubP_39 16 = true := by decide
theorem zubBin_ok_39_21 : checkZubBinI zubCert_39 zubP_39 21 = true := by decide
theorem zubBin_ok_39_26 : checkZubBinI zubCert_39 zubP_39 26 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData39High
