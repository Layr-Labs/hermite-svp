import Submission.BkzMath.ZubrilinaData52HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData52High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_52_5 : checkZubBinI zubCert_52 zubP_52 5 = true := by decide
theorem zubBin_ok_52_10 : checkZubBinI zubCert_52 zubP_52 10 = true := by decide
theorem zubBin_ok_52_15 : checkZubBinI zubCert_52 zubP_52 15 = true := by decide
theorem zubBin_ok_52_20 : checkZubBinI zubCert_52 zubP_52 20 = true := by decide
theorem zubBin_ok_52_25 : checkZubBinI zubCert_52 zubP_52 25 = true := by decide
theorem zubBin_ok_52_30 : checkZubBinI zubCert_52 zubP_52 30 = true := by decide
theorem zubBin_ok_52_35 : checkZubBinI zubCert_52 zubP_52 35 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData52High
