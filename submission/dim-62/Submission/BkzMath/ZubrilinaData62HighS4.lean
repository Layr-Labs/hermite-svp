import Submission.BkzMath.ZubrilinaData62HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData62High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_62_6 : checkZubBinI zubCert_62 zubP_62 6 = true := by decide
theorem zubBin_ok_62_11 : checkZubBinI zubCert_62 zubP_62 11 = true := by decide
theorem zubBin_ok_62_16 : checkZubBinI zubCert_62 zubP_62 16 = true := by decide
theorem zubBin_ok_62_21 : checkZubBinI zubCert_62 zubP_62 21 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData62High
