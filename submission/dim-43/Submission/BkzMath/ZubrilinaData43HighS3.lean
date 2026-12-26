import Submission.BkzMath.ZubrilinaData43HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData43High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_43_5 : checkZubBinI zubCert_43 zubP_43 5 = true := by decide
theorem zubBin_ok_43_10 : checkZubBinI zubCert_43 zubP_43 10 = true := by decide
theorem zubBin_ok_43_15 : checkZubBinI zubCert_43 zubP_43 15 = true := by decide
theorem zubBin_ok_43_20 : checkZubBinI zubCert_43 zubP_43 20 = true := by decide
theorem zubBin_ok_43_25 : checkZubBinI zubCert_43 zubP_43 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData43High
