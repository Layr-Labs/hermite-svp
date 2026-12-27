import Submission.BkzMath.ZubrilinaData59HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData59High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_59_3 : checkZubBinI zubCert_59 zubP_59 3 = true := by decide
theorem zubBin_ok_59_8 : checkZubBinI zubCert_59 zubP_59 8 = true := by decide
theorem zubBin_ok_59_13 : checkZubBinI zubCert_59 zubP_59 13 = true := by decide
theorem zubBin_ok_59_18 : checkZubBinI zubCert_59 zubP_59 18 = true := by decide
theorem zubBin_ok_59_23 : checkZubBinI zubCert_59 zubP_59 23 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData59High
