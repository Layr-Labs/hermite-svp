import Submission.BkzMath.ZubrilinaData41HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData41High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_41_6 : checkZubBinI zubCert_41 zubP_41 6 = true := by decide
theorem zubBin_ok_41_11 : checkZubBinI zubCert_41 zubP_41 11 = true := by decide
theorem zubBin_ok_41_16 : checkZubBinI zubCert_41 zubP_41 16 = true := by decide
theorem zubBin_ok_41_21 : checkZubBinI zubCert_41 zubP_41 21 = true := by decide
theorem zubBin_ok_41_26 : checkZubBinI zubCert_41 zubP_41 26 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData41High
