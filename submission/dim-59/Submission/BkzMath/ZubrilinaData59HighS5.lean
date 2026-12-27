import Submission.BkzMath.ZubrilinaData59HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData59High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_59_7 : checkZubBinI zubCert_59 zubP_59 7 = true := by decide
theorem zubBin_ok_59_12 : checkZubBinI zubCert_59 zubP_59 12 = true := by decide
theorem zubBin_ok_59_17 : checkZubBinI zubCert_59 zubP_59 17 = true := by decide
theorem zubBin_ok_59_22 : checkZubBinI zubCert_59 zubP_59 22 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData59High
