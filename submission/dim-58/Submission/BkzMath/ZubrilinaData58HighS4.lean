import Submission.BkzMath.ZubrilinaData58HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData58High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_58_6 : checkZubBinI zubCert_58 zubP_58 6 = true := by decide
theorem zubBin_ok_58_11 : checkZubBinI zubCert_58 zubP_58 11 = true := by decide
theorem zubBin_ok_58_16 : checkZubBinI zubCert_58 zubP_58 16 = true := by decide
theorem zubBin_ok_58_21 : checkZubBinI zubCert_58 zubP_58 21 = true := by decide
theorem zubBin_ok_58_26 : checkZubBinI zubCert_58 zubP_58 26 = true := by decide
theorem zubBin_ok_58_31 : checkZubBinI zubCert_58 zubP_58 31 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData58High
