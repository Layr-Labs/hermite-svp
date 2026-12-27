import Submission.BkzMath.ZubrilinaData59HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData59High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_59_5 : checkZubBinI zubCert_59 zubP_59 5 = true := by decide
theorem zubBin_ok_59_10 : checkZubBinI zubCert_59 zubP_59 10 = true := by decide
theorem zubBin_ok_59_15 : checkZubBinI zubCert_59 zubP_59 15 = true := by decide
theorem zubBin_ok_59_20 : checkZubBinI zubCert_59 zubP_59 20 = true := by decide
theorem zubBin_ok_59_25 : checkZubBinI zubCert_59 zubP_59 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData59High
