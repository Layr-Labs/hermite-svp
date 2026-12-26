import Submission.BkzMath.ZubrilinaData53HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData53High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_53_3 : checkZubBinI zubCert_53 zubP_53 3 = true := by decide
theorem zubBin_ok_53_8 : checkZubBinI zubCert_53 zubP_53 8 = true := by decide
theorem zubBin_ok_53_13 : checkZubBinI zubCert_53 zubP_53 13 = true := by decide
theorem zubBin_ok_53_18 : checkZubBinI zubCert_53 zubP_53 18 = true := by decide
theorem zubBin_ok_53_23 : checkZubBinI zubCert_53 zubP_53 23 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData53High
