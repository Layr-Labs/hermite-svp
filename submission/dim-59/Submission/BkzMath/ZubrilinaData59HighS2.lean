import Submission.BkzMath.ZubrilinaData59HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData59High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_59_4 : checkZubBinI zubCert_59 zubP_59 4 = true := by decide
theorem zubBin_ok_59_9 : checkZubBinI zubCert_59 zubP_59 9 = true := by decide
theorem zubBin_ok_59_14 : checkZubBinI zubCert_59 zubP_59 14 = true := by decide
theorem zubBin_ok_59_19 : checkZubBinI zubCert_59 zubP_59 19 = true := by decide
theorem zubBin_ok_59_24 : checkZubBinI zubCert_59 zubP_59 24 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData59High
