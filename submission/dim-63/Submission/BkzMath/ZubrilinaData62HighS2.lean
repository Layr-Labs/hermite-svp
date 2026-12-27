import Submission.BkzMath.ZubrilinaData62HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData62High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_62_4 : checkZubBinI zubCert_62 zubP_62 4 = true := by decide
theorem zubBin_ok_62_9 : checkZubBinI zubCert_62 zubP_62 9 = true := by decide
theorem zubBin_ok_62_14 : checkZubBinI zubCert_62 zubP_62 14 = true := by decide
theorem zubBin_ok_62_19 : checkZubBinI zubCert_62 zubP_62 19 = true := by decide
theorem zubBin_ok_62_24 : checkZubBinI zubCert_62 zubP_62 24 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData62High
