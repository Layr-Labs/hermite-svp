import Submission.BkzMath.ZubrilinaData34HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData34High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_34_3 : checkZubBinI zubCert_34 zubP_34 3 = true := by decide
theorem zubBin_ok_34_8 : checkZubBinI zubCert_34 zubP_34 8 = true := by decide
theorem zubBin_ok_34_13 : checkZubBinI zubCert_34 zubP_34 13 = true := by decide
theorem zubBin_ok_34_18 : checkZubBinI zubCert_34 zubP_34 18 = true := by decide
theorem zubBin_ok_34_23 : checkZubBinI zubCert_34 zubP_34 23 = true := by decide
theorem zubBin_ok_34_28 : checkZubBinI zubCert_34 zubP_34 28 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData34High
