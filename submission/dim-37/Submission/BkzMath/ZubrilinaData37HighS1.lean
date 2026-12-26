import Submission.BkzMath.ZubrilinaData37HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData37High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_37_3 : checkZubBinI zubCert_37 zubP_37 3 = true := by decide
theorem zubBin_ok_37_8 : checkZubBinI zubCert_37 zubP_37 8 = true := by decide
theorem zubBin_ok_37_13 : checkZubBinI zubCert_37 zubP_37 13 = true := by decide
theorem zubBin_ok_37_18 : checkZubBinI zubCert_37 zubP_37 18 = true := by decide
theorem zubBin_ok_37_23 : checkZubBinI zubCert_37 zubP_37 23 = true := by decide
theorem zubBin_ok_37_28 : checkZubBinI zubCert_37 zubP_37 28 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData37High
