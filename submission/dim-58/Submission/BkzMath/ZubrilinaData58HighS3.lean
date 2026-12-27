import Submission.BkzMath.ZubrilinaData58HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData58High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_58_5 : checkZubBinI zubCert_58 zubP_58 5 = true := by decide
theorem zubBin_ok_58_10 : checkZubBinI zubCert_58 zubP_58 10 = true := by decide
theorem zubBin_ok_58_15 : checkZubBinI zubCert_58 zubP_58 15 = true := by decide
theorem zubBin_ok_58_20 : checkZubBinI zubCert_58 zubP_58 20 = true := by decide
theorem zubBin_ok_58_25 : checkZubBinI zubCert_58 zubP_58 25 = true := by decide
theorem zubBin_ok_58_30 : checkZubBinI zubCert_58 zubP_58 30 = true := by decide
theorem zubBin_ok_58_35 : checkZubBinI zubCert_58 zubP_58 35 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData58High
