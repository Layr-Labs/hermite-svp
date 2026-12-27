import Submission.BkzMath.ZubrilinaData62HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData62High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_62_3 : checkZubBinI zubCert_62 zubP_62 3 = true := by decide
theorem zubBin_ok_62_8 : checkZubBinI zubCert_62 zubP_62 8 = true := by decide
theorem zubBin_ok_62_13 : checkZubBinI zubCert_62 zubP_62 13 = true := by decide
theorem zubBin_ok_62_18 : checkZubBinI zubCert_62 zubP_62 18 = true := by decide
theorem zubBin_ok_62_23 : checkZubBinI zubCert_62 zubP_62 23 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData62High
