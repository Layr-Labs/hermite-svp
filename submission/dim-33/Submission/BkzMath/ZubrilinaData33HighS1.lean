import Submission.BkzMath.ZubrilinaData33HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData33High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_33_3 : checkZubBinI zubCert_33 zubP_33 3 = true := by decide
theorem zubBin_ok_33_8 : checkZubBinI zubCert_33 zubP_33 8 = true := by decide
theorem zubBin_ok_33_13 : checkZubBinI zubCert_33 zubP_33 13 = true := by decide
theorem zubBin_ok_33_18 : checkZubBinI zubCert_33 zubP_33 18 = true := by decide
theorem zubBin_ok_33_23 : checkZubBinI zubCert_33 zubP_33 23 = true := by decide
theorem zubBin_ok_33_28 : checkZubBinI zubCert_33 zubP_33 28 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData33High
