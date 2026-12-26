import Submission.BkzMath.ZubrilinaData37HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData37High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_37_7 : checkZubBinI zubCert_37 zubP_37 7 = true := by decide
theorem zubBin_ok_37_12 : checkZubBinI zubCert_37 zubP_37 12 = true := by decide
theorem zubBin_ok_37_17 : checkZubBinI zubCert_37 zubP_37 17 = true := by decide
theorem zubBin_ok_37_22 : checkZubBinI zubCert_37 zubP_37 22 = true := by decide
theorem zubBin_ok_37_27 : checkZubBinI zubCert_37 zubP_37 27 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData37High
