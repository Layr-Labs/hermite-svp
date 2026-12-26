import Submission.BkzMath.ZubrilinaData47HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData47High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_47_5 : checkZubBinI zubCert_47 zubP_47 5 = true := by decide
theorem zubBin_ok_47_10 : checkZubBinI zubCert_47 zubP_47 10 = true := by decide
theorem zubBin_ok_47_15 : checkZubBinI zubCert_47 zubP_47 15 = true := by decide
theorem zubBin_ok_47_20 : checkZubBinI zubCert_47 zubP_47 20 = true := by decide
theorem zubBin_ok_47_25 : checkZubBinI zubCert_47 zubP_47 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData47High
