import Submission.BkzMath.ZubrilinaData57HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData57High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_57_3 : checkZubBinI zubCert_57 zubP_57 3 = true := by decide
theorem zubBin_ok_57_8 : checkZubBinI zubCert_57 zubP_57 8 = true := by decide
theorem zubBin_ok_57_13 : checkZubBinI zubCert_57 zubP_57 13 = true := by decide
theorem zubBin_ok_57_18 : checkZubBinI zubCert_57 zubP_57 18 = true := by decide
theorem zubBin_ok_57_23 : checkZubBinI zubCert_57 zubP_57 23 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData57High
