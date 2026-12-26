import Submission.BkzMath.ZubrilinaData43HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData43High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_43_3 : checkZubBinI zubCert_43 zubP_43 3 = true := by decide
theorem zubBin_ok_43_8 : checkZubBinI zubCert_43 zubP_43 8 = true := by decide
theorem zubBin_ok_43_13 : checkZubBinI zubCert_43 zubP_43 13 = true := by decide
theorem zubBin_ok_43_18 : checkZubBinI zubCert_43 zubP_43 18 = true := by decide
theorem zubBin_ok_43_23 : checkZubBinI zubCert_43 zubP_43 23 = true := by decide
theorem zubBin_ok_43_28 : checkZubBinI zubCert_43 zubP_43 28 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData43High
