import Submission.BkzMath.ZubrilinaData41HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData41High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_41_5 : checkZubBinI zubCert_41 zubP_41 5 = true := by decide
theorem zubBin_ok_41_10 : checkZubBinI zubCert_41 zubP_41 10 = true := by decide
theorem zubBin_ok_41_15 : checkZubBinI zubCert_41 zubP_41 15 = true := by decide
theorem zubBin_ok_41_20 : checkZubBinI zubCert_41 zubP_41 20 = true := by decide
theorem zubBin_ok_41_25 : checkZubBinI zubCert_41 zubP_41 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData41High
