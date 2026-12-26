import Submission.BkzMath.ZubrilinaData39HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData39High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_39_3 : checkZubBinI zubCert_39 zubP_39 3 = true := by decide
theorem zubBin_ok_39_8 : checkZubBinI zubCert_39 zubP_39 8 = true := by decide
theorem zubBin_ok_39_13 : checkZubBinI zubCert_39 zubP_39 13 = true := by decide
theorem zubBin_ok_39_18 : checkZubBinI zubCert_39 zubP_39 18 = true := by decide
theorem zubBin_ok_39_23 : checkZubBinI zubCert_39 zubP_39 23 = true := by decide
theorem zubBin_ok_39_28 : checkZubBinI zubCert_39 zubP_39 28 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData39High
