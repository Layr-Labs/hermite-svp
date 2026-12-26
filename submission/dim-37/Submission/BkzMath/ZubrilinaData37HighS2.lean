import Submission.BkzMath.ZubrilinaData37HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData37High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_37_4 : checkZubBinI zubCert_37 zubP_37 4 = true := by decide
theorem zubBin_ok_37_9 : checkZubBinI zubCert_37 zubP_37 9 = true := by decide
theorem zubBin_ok_37_14 : checkZubBinI zubCert_37 zubP_37 14 = true := by decide
theorem zubBin_ok_37_19 : checkZubBinI zubCert_37 zubP_37 19 = true := by decide
theorem zubBin_ok_37_24 : checkZubBinI zubCert_37 zubP_37 24 = true := by decide
theorem zubBin_ok_37_29 : checkZubBinI zubCert_37 zubP_37 29 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData37High
