import Submission.BkzMath.ZubrilinaData45HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData45High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_45_5 : checkZubBinI zubCert_45 zubP_45 5 = true := by decide
theorem zubBin_ok_45_10 : checkZubBinI zubCert_45 zubP_45 10 = true := by decide
theorem zubBin_ok_45_15 : checkZubBinI zubCert_45 zubP_45 15 = true := by decide
theorem zubBin_ok_45_20 : checkZubBinI zubCert_45 zubP_45 20 = true := by decide
theorem zubBin_ok_45_25 : checkZubBinI zubCert_45 zubP_45 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData45High
