import Submission.BkzMath.ZubrilinaData63HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData63High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_63_4 : checkZubBinI zubCert_63 zubP_63 4 = true := by decide
theorem zubBin_ok_63_9 : checkZubBinI zubCert_63 zubP_63 9 = true := by decide
theorem zubBin_ok_63_14 : checkZubBinI zubCert_63 zubP_63 14 = true := by decide
theorem zubBin_ok_63_19 : checkZubBinI zubCert_63 zubP_63 19 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData63High
