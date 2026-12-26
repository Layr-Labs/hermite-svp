import Submission.BkzMath.ZubrilinaData57HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData57High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_57_6 : checkZubBinI zubCert_57 zubP_57 6 = true := by decide
theorem zubBin_ok_57_11 : checkZubBinI zubCert_57 zubP_57 11 = true := by decide
theorem zubBin_ok_57_16 : checkZubBinI zubCert_57 zubP_57 16 = true := by decide
theorem zubBin_ok_57_21 : checkZubBinI zubCert_57 zubP_57 21 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData57High
