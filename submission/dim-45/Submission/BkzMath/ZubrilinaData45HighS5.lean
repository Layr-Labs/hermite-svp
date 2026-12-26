import Submission.BkzMath.ZubrilinaData45HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData45High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_45_7 : checkZubBinI zubCert_45 zubP_45 7 = true := by decide
theorem zubBin_ok_45_12 : checkZubBinI zubCert_45 zubP_45 12 = true := by decide
theorem zubBin_ok_45_17 : checkZubBinI zubCert_45 zubP_45 17 = true := by decide
theorem zubBin_ok_45_22 : checkZubBinI zubCert_45 zubP_45 22 = true := by decide
theorem zubBin_ok_45_27 : checkZubBinI zubCert_45 zubP_45 27 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData45High
