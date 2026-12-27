import Submission.BkzMath.ZubrilinaData63HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData63High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_63_6 : checkZubBinI zubCert_63 zubP_63 6 = true := by decide
theorem zubBin_ok_63_11 : checkZubBinI zubCert_63 zubP_63 11 = true := by decide
theorem zubBin_ok_63_16 : checkZubBinI zubCert_63 zubP_63 16 = true := by decide
theorem zubBin_ok_63_21 : checkZubBinI zubCert_63 zubP_63 21 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData63High
