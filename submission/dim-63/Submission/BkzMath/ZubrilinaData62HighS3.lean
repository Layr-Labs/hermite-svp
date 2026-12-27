import Submission.BkzMath.ZubrilinaData62HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData62High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_62_5 : checkZubBinI zubCert_62 zubP_62 5 = true := by decide
theorem zubBin_ok_62_10 : checkZubBinI zubCert_62 zubP_62 10 = true := by decide
theorem zubBin_ok_62_15 : checkZubBinI zubCert_62 zubP_62 15 = true := by decide
theorem zubBin_ok_62_20 : checkZubBinI zubCert_62 zubP_62 20 = true := by decide
theorem zubBin_ok_62_25 : checkZubBinI zubCert_62 zubP_62 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData62High
