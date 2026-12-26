import Submission.BkzMath.ZubrilinaData33HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData33High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_33_5 : checkZubBinI zubCert_33 zubP_33 5 = true := by decide
theorem zubBin_ok_33_10 : checkZubBinI zubCert_33 zubP_33 10 = true := by decide
theorem zubBin_ok_33_15 : checkZubBinI zubCert_33 zubP_33 15 = true := by decide
theorem zubBin_ok_33_20 : checkZubBinI zubCert_33 zubP_33 20 = true := by decide
theorem zubBin_ok_33_25 : checkZubBinI zubCert_33 zubP_33 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData33High
