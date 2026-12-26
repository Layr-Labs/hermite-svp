import Submission.BkzMath.ZubrilinaData33HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData33High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_33_7 : checkZubBinI zubCert_33 zubP_33 7 = true := by decide
theorem zubBin_ok_33_12 : checkZubBinI zubCert_33 zubP_33 12 = true := by decide
theorem zubBin_ok_33_17 : checkZubBinI zubCert_33 zubP_33 17 = true := by decide
theorem zubBin_ok_33_22 : checkZubBinI zubCert_33 zubP_33 22 = true := by decide
theorem zubBin_ok_33_27 : checkZubBinI zubCert_33 zubP_33 27 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData33High
