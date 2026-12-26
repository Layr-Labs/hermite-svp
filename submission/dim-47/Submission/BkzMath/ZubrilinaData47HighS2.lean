import Submission.BkzMath.ZubrilinaData47HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData47High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_47_4 : checkZubBinI zubCert_47 zubP_47 4 = true := by decide
theorem zubBin_ok_47_9 : checkZubBinI zubCert_47 zubP_47 9 = true := by decide
theorem zubBin_ok_47_14 : checkZubBinI zubCert_47 zubP_47 14 = true := by decide
theorem zubBin_ok_47_19 : checkZubBinI zubCert_47 zubP_47 19 = true := by decide
theorem zubBin_ok_47_24 : checkZubBinI zubCert_47 zubP_47 24 = true := by decide
theorem zubBin_ok_47_29 : checkZubBinI zubCert_47 zubP_47 29 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData47High
