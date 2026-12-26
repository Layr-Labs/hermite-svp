import Submission.BkzMath.ZubrilinaData47HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData47High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_47_7 : checkZubBinI zubCert_47 zubP_47 7 = true := by decide
theorem zubBin_ok_47_12 : checkZubBinI zubCert_47 zubP_47 12 = true := by decide
theorem zubBin_ok_47_17 : checkZubBinI zubCert_47 zubP_47 17 = true := by decide
theorem zubBin_ok_47_22 : checkZubBinI zubCert_47 zubP_47 22 = true := by decide
theorem zubBin_ok_47_27 : checkZubBinI zubCert_47 zubP_47 27 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData47High
