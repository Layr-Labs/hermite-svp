import Submission.BkzMath.ZubrilinaData58HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData58High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_58_4 : checkZubBinI zubCert_58 zubP_58 4 = true := by decide
theorem zubBin_ok_58_9 : checkZubBinI zubCert_58 zubP_58 9 = true := by decide
theorem zubBin_ok_58_14 : checkZubBinI zubCert_58 zubP_58 14 = true := by decide
theorem zubBin_ok_58_19 : checkZubBinI zubCert_58 zubP_58 19 = true := by decide
theorem zubBin_ok_58_24 : checkZubBinI zubCert_58 zubP_58 24 = true := by decide
theorem zubBin_ok_58_29 : checkZubBinI zubCert_58 zubP_58 29 = true := by decide
theorem zubBin_ok_58_34 : checkZubBinI zubCert_58 zubP_58 34 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData58High
