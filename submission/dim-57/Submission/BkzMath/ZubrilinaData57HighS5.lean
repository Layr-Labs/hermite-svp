import Submission.BkzMath.ZubrilinaData57HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData57High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_57_7 : checkZubBinI zubCert_57 zubP_57 7 = true := by decide
theorem zubBin_ok_57_12 : checkZubBinI zubCert_57 zubP_57 12 = true := by decide
theorem zubBin_ok_57_17 : checkZubBinI zubCert_57 zubP_57 17 = true := by decide
theorem zubBin_ok_57_22 : checkZubBinI zubCert_57 zubP_57 22 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData57High
