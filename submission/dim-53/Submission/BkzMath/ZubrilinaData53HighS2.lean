import Submission.BkzMath.ZubrilinaData53HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData53High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_53_4 : checkZubBinI zubCert_53 zubP_53 4 = true := by decide
theorem zubBin_ok_53_9 : checkZubBinI zubCert_53 zubP_53 9 = true := by decide
theorem zubBin_ok_53_14 : checkZubBinI zubCert_53 zubP_53 14 = true := by decide
theorem zubBin_ok_53_19 : checkZubBinI zubCert_53 zubP_53 19 = true := by decide
theorem zubBin_ok_53_24 : checkZubBinI zubCert_53 zubP_53 24 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData53High
