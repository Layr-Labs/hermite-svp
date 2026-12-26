import Submission.BkzMath.ZubrilinaData57HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData57High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_57_5 : checkZubBinI zubCert_57 zubP_57 5 = true := by decide
theorem zubBin_ok_57_10 : checkZubBinI zubCert_57 zubP_57 10 = true := by decide
theorem zubBin_ok_57_15 : checkZubBinI zubCert_57 zubP_57 15 = true := by decide
theorem zubBin_ok_57_20 : checkZubBinI zubCert_57 zubP_57 20 = true := by decide
theorem zubBin_ok_57_25 : checkZubBinI zubCert_57 zubP_57 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData57High
