import Submission.BkzMath.ZubrilinaData41HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData41High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_41_7 : checkZubBinI zubCert_41 zubP_41 7 = true := by decide
theorem zubBin_ok_41_12 : checkZubBinI zubCert_41 zubP_41 12 = true := by decide
theorem zubBin_ok_41_17 : checkZubBinI zubCert_41 zubP_41 17 = true := by decide
theorem zubBin_ok_41_22 : checkZubBinI zubCert_41 zubP_41 22 = true := by decide
theorem zubBin_ok_41_27 : checkZubBinI zubCert_41 zubP_41 27 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData41High
