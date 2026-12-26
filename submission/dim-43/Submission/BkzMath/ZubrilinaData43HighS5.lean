import Submission.BkzMath.ZubrilinaData43HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData43High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_43_7 : checkZubBinI zubCert_43 zubP_43 7 = true := by decide
theorem zubBin_ok_43_12 : checkZubBinI zubCert_43 zubP_43 12 = true := by decide
theorem zubBin_ok_43_17 : checkZubBinI zubCert_43 zubP_43 17 = true := by decide
theorem zubBin_ok_43_22 : checkZubBinI zubCert_43 zubP_43 22 = true := by decide
theorem zubBin_ok_43_27 : checkZubBinI zubCert_43 zubP_43 27 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData43High
