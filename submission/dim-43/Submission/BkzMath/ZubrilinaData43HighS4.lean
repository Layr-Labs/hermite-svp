import Submission.BkzMath.ZubrilinaData43HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData43High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_43_6 : checkZubBinI zubCert_43 zubP_43 6 = true := by decide
theorem zubBin_ok_43_11 : checkZubBinI zubCert_43 zubP_43 11 = true := by decide
theorem zubBin_ok_43_16 : checkZubBinI zubCert_43 zubP_43 16 = true := by decide
theorem zubBin_ok_43_21 : checkZubBinI zubCert_43 zubP_43 21 = true := by decide
theorem zubBin_ok_43_26 : checkZubBinI zubCert_43 zubP_43 26 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData43High
