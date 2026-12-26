import Submission.BkzMath.ZubrilinaData47HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData47High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_47_3 : checkZubBinI zubCert_47 zubP_47 3 = true := by decide
theorem zubBin_ok_47_8 : checkZubBinI zubCert_47 zubP_47 8 = true := by decide
theorem zubBin_ok_47_13 : checkZubBinI zubCert_47 zubP_47 13 = true := by decide
theorem zubBin_ok_47_18 : checkZubBinI zubCert_47 zubP_47 18 = true := by decide
theorem zubBin_ok_47_23 : checkZubBinI zubCert_47 zubP_47 23 = true := by decide
theorem zubBin_ok_47_28 : checkZubBinI zubCert_47 zubP_47 28 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData47High
