import Submission.BkzMath.ZubrilinaData57HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData57High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_57_4 : checkZubBinI zubCert_57 zubP_57 4 = true := by decide
theorem zubBin_ok_57_9 : checkZubBinI zubCert_57 zubP_57 9 = true := by decide
theorem zubBin_ok_57_14 : checkZubBinI zubCert_57 zubP_57 14 = true := by decide
theorem zubBin_ok_57_19 : checkZubBinI zubCert_57 zubP_57 19 = true := by decide
theorem zubBin_ok_57_24 : checkZubBinI zubCert_57 zubP_57 24 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData57High
