import Submission.BkzMath.ZubrilinaData53HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData53High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_53_5 : checkZubBinI zubCert_53 zubP_53 5 = true := by decide
theorem zubBin_ok_53_10 : checkZubBinI zubCert_53 zubP_53 10 = true := by decide
theorem zubBin_ok_53_15 : checkZubBinI zubCert_53 zubP_53 15 = true := by decide
theorem zubBin_ok_53_20 : checkZubBinI zubCert_53 zubP_53 20 = true := by decide
theorem zubBin_ok_53_25 : checkZubBinI zubCert_53 zubP_53 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData53High
