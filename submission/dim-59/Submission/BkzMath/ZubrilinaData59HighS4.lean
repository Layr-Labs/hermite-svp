import Submission.BkzMath.ZubrilinaData59HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData59High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_59_6 : checkZubBinI zubCert_59 zubP_59 6 = true := by decide
theorem zubBin_ok_59_11 : checkZubBinI zubCert_59 zubP_59 11 = true := by decide
theorem zubBin_ok_59_16 : checkZubBinI zubCert_59 zubP_59 16 = true := by decide
theorem zubBin_ok_59_21 : checkZubBinI zubCert_59 zubP_59 21 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData59High
