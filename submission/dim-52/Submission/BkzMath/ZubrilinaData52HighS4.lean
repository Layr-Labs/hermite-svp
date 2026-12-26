import Submission.BkzMath.ZubrilinaData52HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData52High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_52_6 : checkZubBinI zubCert_52 zubP_52 6 = true := by decide
theorem zubBin_ok_52_11 : checkZubBinI zubCert_52 zubP_52 11 = true := by decide
theorem zubBin_ok_52_16 : checkZubBinI zubCert_52 zubP_52 16 = true := by decide
theorem zubBin_ok_52_21 : checkZubBinI zubCert_52 zubP_52 21 = true := by decide
theorem zubBin_ok_52_26 : checkZubBinI zubCert_52 zubP_52 26 = true := by decide
theorem zubBin_ok_52_31 : checkZubBinI zubCert_52 zubP_52 31 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData52High
