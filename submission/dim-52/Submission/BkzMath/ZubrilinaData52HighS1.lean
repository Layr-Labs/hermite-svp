import Submission.BkzMath.ZubrilinaData52HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData52High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_52_3 : checkZubBinI zubCert_52 zubP_52 3 = true := by decide
theorem zubBin_ok_52_8 : checkZubBinI zubCert_52 zubP_52 8 = true := by decide
theorem zubBin_ok_52_13 : checkZubBinI zubCert_52 zubP_52 13 = true := by decide
theorem zubBin_ok_52_18 : checkZubBinI zubCert_52 zubP_52 18 = true := by decide
theorem zubBin_ok_52_23 : checkZubBinI zubCert_52 zubP_52 23 = true := by decide
theorem zubBin_ok_52_28 : checkZubBinI zubCert_52 zubP_52 28 = true := by decide
theorem zubBin_ok_52_33 : checkZubBinI zubCert_52 zubP_52 33 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData52High
