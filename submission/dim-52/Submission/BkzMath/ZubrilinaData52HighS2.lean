import Submission.BkzMath.ZubrilinaData52HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData52High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_52_4 : checkZubBinI zubCert_52 zubP_52 4 = true := by decide
theorem zubBin_ok_52_9 : checkZubBinI zubCert_52 zubP_52 9 = true := by decide
theorem zubBin_ok_52_14 : checkZubBinI zubCert_52 zubP_52 14 = true := by decide
theorem zubBin_ok_52_19 : checkZubBinI zubCert_52 zubP_52 19 = true := by decide
theorem zubBin_ok_52_24 : checkZubBinI zubCert_52 zubP_52 24 = true := by decide
theorem zubBin_ok_52_29 : checkZubBinI zubCert_52 zubP_52 29 = true := by decide
theorem zubBin_ok_52_34 : checkZubBinI zubCert_52 zubP_52 34 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData52High
