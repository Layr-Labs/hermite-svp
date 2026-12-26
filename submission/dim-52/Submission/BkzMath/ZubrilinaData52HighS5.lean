import Submission.BkzMath.ZubrilinaData52HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData52High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_52_7 : checkZubBinI zubCert_52 zubP_52 7 = true := by decide
theorem zubBin_ok_52_12 : checkZubBinI zubCert_52 zubP_52 12 = true := by decide
theorem zubBin_ok_52_17 : checkZubBinI zubCert_52 zubP_52 17 = true := by decide
theorem zubBin_ok_52_22 : checkZubBinI zubCert_52 zubP_52 22 = true := by decide
theorem zubBin_ok_52_27 : checkZubBinI zubCert_52 zubP_52 27 = true := by decide
theorem zubBin_ok_52_32 : checkZubBinI zubCert_52 zubP_52 32 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData52High
