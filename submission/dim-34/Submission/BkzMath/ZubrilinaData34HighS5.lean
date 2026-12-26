import Submission.BkzMath.ZubrilinaData34HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData34High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_34_7 : checkZubBinI zubCert_34 zubP_34 7 = true := by decide
theorem zubBin_ok_34_12 : checkZubBinI zubCert_34 zubP_34 12 = true := by decide
theorem zubBin_ok_34_17 : checkZubBinI zubCert_34 zubP_34 17 = true := by decide
theorem zubBin_ok_34_22 : checkZubBinI zubCert_34 zubP_34 22 = true := by decide
theorem zubBin_ok_34_27 : checkZubBinI zubCert_34 zubP_34 27 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData34High
