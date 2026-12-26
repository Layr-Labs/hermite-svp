import Submission.BkzMath.ZubrilinaData41HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData41High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_41_3 : checkZubBinI zubCert_41 zubP_41 3 = true := by decide
theorem zubBin_ok_41_8 : checkZubBinI zubCert_41 zubP_41 8 = true := by decide
theorem zubBin_ok_41_13 : checkZubBinI zubCert_41 zubP_41 13 = true := by decide
theorem zubBin_ok_41_18 : checkZubBinI zubCert_41 zubP_41 18 = true := by decide
theorem zubBin_ok_41_23 : checkZubBinI zubCert_41 zubP_41 23 = true := by decide
theorem zubBin_ok_41_28 : checkZubBinI zubCert_41 zubP_41 28 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData41High
