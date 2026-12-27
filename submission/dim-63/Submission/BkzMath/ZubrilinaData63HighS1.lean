import Submission.BkzMath.ZubrilinaData63HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData63High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_63_3 : checkZubBinI zubCert_63 zubP_63 3 = true := by decide
theorem zubBin_ok_63_8 : checkZubBinI zubCert_63 zubP_63 8 = true := by decide
theorem zubBin_ok_63_13 : checkZubBinI zubCert_63 zubP_63 13 = true := by decide
theorem zubBin_ok_63_18 : checkZubBinI zubCert_63 zubP_63 18 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData63High
