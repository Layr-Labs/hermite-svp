import Submission.BkzMath.ZubrilinaData58HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData58High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_58_7 : checkZubBinI zubCert_58 zubP_58 7 = true := by decide
theorem zubBin_ok_58_12 : checkZubBinI zubCert_58 zubP_58 12 = true := by decide
theorem zubBin_ok_58_17 : checkZubBinI zubCert_58 zubP_58 17 = true := by decide
theorem zubBin_ok_58_22 : checkZubBinI zubCert_58 zubP_58 22 = true := by decide
theorem zubBin_ok_58_27 : checkZubBinI zubCert_58 zubP_58 27 = true := by decide
theorem zubBin_ok_58_32 : checkZubBinI zubCert_58 zubP_58 32 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData58High
