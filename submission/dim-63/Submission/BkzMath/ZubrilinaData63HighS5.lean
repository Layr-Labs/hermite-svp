import Submission.BkzMath.ZubrilinaData63HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData63High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_63_7 : checkZubBinI zubCert_63 zubP_63 7 = true := by decide
theorem zubBin_ok_63_12 : checkZubBinI zubCert_63 zubP_63 12 = true := by decide
theorem zubBin_ok_63_17 : checkZubBinI zubCert_63 zubP_63 17 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData63High
