import Submission.BkzMath.ZubrilinaData33HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData33High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_33_4 : checkZubBinI zubCert_33 zubP_33 4 = true := by decide
theorem zubBin_ok_33_9 : checkZubBinI zubCert_33 zubP_33 9 = true := by decide
theorem zubBin_ok_33_14 : checkZubBinI zubCert_33 zubP_33 14 = true := by decide
theorem zubBin_ok_33_19 : checkZubBinI zubCert_33 zubP_33 19 = true := by decide
theorem zubBin_ok_33_24 : checkZubBinI zubCert_33 zubP_33 24 = true := by decide
theorem zubBin_ok_33_29 : checkZubBinI zubCert_33 zubP_33 29 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData33High
