import Submission.BkzMath.ZubrilinaData62HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData62High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_62_7 : checkZubBinI zubCert_62 zubP_62 7 = true := by decide
theorem zubBin_ok_62_12 : checkZubBinI zubCert_62 zubP_62 12 = true := by decide
theorem zubBin_ok_62_17 : checkZubBinI zubCert_62 zubP_62 17 = true := by decide
theorem zubBin_ok_62_22 : checkZubBinI zubCert_62 zubP_62 22 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData62High
