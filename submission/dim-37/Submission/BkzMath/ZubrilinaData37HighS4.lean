import Submission.BkzMath.ZubrilinaData37HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData37High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_37_6 : checkZubBinI zubCert_37 zubP_37 6 = true := by decide
theorem zubBin_ok_37_11 : checkZubBinI zubCert_37 zubP_37 11 = true := by decide
theorem zubBin_ok_37_16 : checkZubBinI zubCert_37 zubP_37 16 = true := by decide
theorem zubBin_ok_37_21 : checkZubBinI zubCert_37 zubP_37 21 = true := by decide
theorem zubBin_ok_37_26 : checkZubBinI zubCert_37 zubP_37 26 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData37High
