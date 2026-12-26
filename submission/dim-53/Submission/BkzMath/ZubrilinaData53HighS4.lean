import Submission.BkzMath.ZubrilinaData53HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData53High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_53_6 : checkZubBinI zubCert_53 zubP_53 6 = true := by decide
theorem zubBin_ok_53_11 : checkZubBinI zubCert_53 zubP_53 11 = true := by decide
theorem zubBin_ok_53_16 : checkZubBinI zubCert_53 zubP_53 16 = true := by decide
theorem zubBin_ok_53_21 : checkZubBinI zubCert_53 zubP_53 21 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData53High
