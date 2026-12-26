import Submission.BkzMath.ZubrilinaData43HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData43High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_43_4 : checkZubBinI zubCert_43 zubP_43 4 = true := by decide
theorem zubBin_ok_43_9 : checkZubBinI zubCert_43 zubP_43 9 = true := by decide
theorem zubBin_ok_43_14 : checkZubBinI zubCert_43 zubP_43 14 = true := by decide
theorem zubBin_ok_43_19 : checkZubBinI zubCert_43 zubP_43 19 = true := by decide
theorem zubBin_ok_43_24 : checkZubBinI zubCert_43 zubP_43 24 = true := by decide
theorem zubBin_ok_43_29 : checkZubBinI zubCert_43 zubP_43 29 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData43High
