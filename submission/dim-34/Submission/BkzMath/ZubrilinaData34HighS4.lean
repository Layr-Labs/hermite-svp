import Submission.BkzMath.ZubrilinaData34HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData34High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_34_6 : checkZubBinI zubCert_34 zubP_34 6 = true := by decide
theorem zubBin_ok_34_11 : checkZubBinI zubCert_34 zubP_34 11 = true := by decide
theorem zubBin_ok_34_16 : checkZubBinI zubCert_34 zubP_34 16 = true := by decide
theorem zubBin_ok_34_21 : checkZubBinI zubCert_34 zubP_34 21 = true := by decide
theorem zubBin_ok_34_26 : checkZubBinI zubCert_34 zubP_34 26 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData34High
