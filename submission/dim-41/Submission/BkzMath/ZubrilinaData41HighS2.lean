import Submission.BkzMath.ZubrilinaData41HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData41High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_41_4 : checkZubBinI zubCert_41 zubP_41 4 = true := by decide
theorem zubBin_ok_41_9 : checkZubBinI zubCert_41 zubP_41 9 = true := by decide
theorem zubBin_ok_41_14 : checkZubBinI zubCert_41 zubP_41 14 = true := by decide
theorem zubBin_ok_41_19 : checkZubBinI zubCert_41 zubP_41 19 = true := by decide
theorem zubBin_ok_41_24 : checkZubBinI zubCert_41 zubP_41 24 = true := by decide
theorem zubBin_ok_41_29 : checkZubBinI zubCert_41 zubP_41 29 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData41High
