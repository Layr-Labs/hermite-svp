import Submission.BkzMath.ZubrilinaData37HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData37High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_37_5 : checkZubBinI zubCert_37 zubP_37 5 = true := by decide
theorem zubBin_ok_37_10 : checkZubBinI zubCert_37 zubP_37 10 = true := by decide
theorem zubBin_ok_37_15 : checkZubBinI zubCert_37 zubP_37 15 = true := by decide
theorem zubBin_ok_37_20 : checkZubBinI zubCert_37 zubP_37 20 = true := by decide
theorem zubBin_ok_37_25 : checkZubBinI zubCert_37 zubP_37 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData37High
