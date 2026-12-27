import Submission.BkzMath.ZubrilinaData63HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData63High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_63_5 : checkZubBinI zubCert_63 zubP_63 5 = true := by decide
theorem zubBin_ok_63_10 : checkZubBinI zubCert_63 zubP_63 10 = true := by decide
theorem zubBin_ok_63_15 : checkZubBinI zubCert_63 zubP_63 15 = true := by decide
theorem zubBin_ok_63_20 : checkZubBinI zubCert_63 zubP_63 20 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData63High
