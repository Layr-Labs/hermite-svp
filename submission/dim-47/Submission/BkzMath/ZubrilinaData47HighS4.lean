import Submission.BkzMath.ZubrilinaData47HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData47High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_47_6 : checkZubBinI zubCert_47 zubP_47 6 = true := by decide
theorem zubBin_ok_47_11 : checkZubBinI zubCert_47 zubP_47 11 = true := by decide
theorem zubBin_ok_47_16 : checkZubBinI zubCert_47 zubP_47 16 = true := by decide
theorem zubBin_ok_47_21 : checkZubBinI zubCert_47 zubP_47 21 = true := by decide
theorem zubBin_ok_47_26 : checkZubBinI zubCert_47 zubP_47 26 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData47High
