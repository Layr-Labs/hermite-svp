import Submission.BkzMath.ZubrilinaData58HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData58High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_58_3 : checkZubBinI zubCert_58 zubP_58 3 = true := by decide
theorem zubBin_ok_58_8 : checkZubBinI zubCert_58 zubP_58 8 = true := by decide
theorem zubBin_ok_58_13 : checkZubBinI zubCert_58 zubP_58 13 = true := by decide
theorem zubBin_ok_58_18 : checkZubBinI zubCert_58 zubP_58 18 = true := by decide
theorem zubBin_ok_58_23 : checkZubBinI zubCert_58 zubP_58 23 = true := by decide
theorem zubBin_ok_58_28 : checkZubBinI zubCert_58 zubP_58 28 = true := by decide
theorem zubBin_ok_58_33 : checkZubBinI zubCert_58 zubP_58 33 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData58High
