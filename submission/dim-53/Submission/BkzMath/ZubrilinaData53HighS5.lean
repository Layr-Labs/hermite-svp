import Submission.BkzMath.ZubrilinaData53HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData53High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_53_7 : checkZubBinI zubCert_53 zubP_53 7 = true := by decide
theorem zubBin_ok_53_12 : checkZubBinI zubCert_53 zubP_53 12 = true := by decide
theorem zubBin_ok_53_17 : checkZubBinI zubCert_53 zubP_53 17 = true := by decide
theorem zubBin_ok_53_22 : checkZubBinI zubCert_53 zubP_53 22 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData53High
