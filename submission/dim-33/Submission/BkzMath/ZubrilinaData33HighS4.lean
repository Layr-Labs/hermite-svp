import Submission.BkzMath.ZubrilinaData33HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData33High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_33_6 : checkZubBinI zubCert_33 zubP_33 6 = true := by decide
theorem zubBin_ok_33_11 : checkZubBinI zubCert_33 zubP_33 11 = true := by decide
theorem zubBin_ok_33_16 : checkZubBinI zubCert_33 zubP_33 16 = true := by decide
theorem zubBin_ok_33_21 : checkZubBinI zubCert_33 zubP_33 21 = true := by decide
theorem zubBin_ok_33_26 : checkZubBinI zubCert_33 zubP_33 26 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData33High
