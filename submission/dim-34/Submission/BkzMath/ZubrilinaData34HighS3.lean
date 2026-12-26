import Submission.BkzMath.ZubrilinaData34HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData34High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_34_5 : checkZubBinI zubCert_34 zubP_34 5 = true := by decide
theorem zubBin_ok_34_10 : checkZubBinI zubCert_34 zubP_34 10 = true := by decide
theorem zubBin_ok_34_15 : checkZubBinI zubCert_34 zubP_34 15 = true := by decide
theorem zubBin_ok_34_20 : checkZubBinI zubCert_34 zubP_34 20 = true := by decide
theorem zubBin_ok_34_25 : checkZubBinI zubCert_34 zubP_34 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData34High
