import Submission.BkzMath.ZubrilinaData34HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData34High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_34_4 : checkZubBinI zubCert_34 zubP_34 4 = true := by decide
theorem zubBin_ok_34_9 : checkZubBinI zubCert_34 zubP_34 9 = true := by decide
theorem zubBin_ok_34_14 : checkZubBinI zubCert_34 zubP_34 14 = true := by decide
theorem zubBin_ok_34_19 : checkZubBinI zubCert_34 zubP_34 19 = true := by decide
theorem zubBin_ok_34_24 : checkZubBinI zubCert_34 zubP_34 24 = true := by decide
theorem zubBin_ok_34_29 : checkZubBinI zubCert_34 zubP_34 29 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData34High
