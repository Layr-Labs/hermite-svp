import Submission.BkzMath.ZubrilinaData45HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData45High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_45_3 : checkZubBinI zubCert_45 zubP_45 3 = true := by decide
theorem zubBin_ok_45_8 : checkZubBinI zubCert_45 zubP_45 8 = true := by decide
theorem zubBin_ok_45_13 : checkZubBinI zubCert_45 zubP_45 13 = true := by decide
theorem zubBin_ok_45_18 : checkZubBinI zubCert_45 zubP_45 18 = true := by decide
theorem zubBin_ok_45_23 : checkZubBinI zubCert_45 zubP_45 23 = true := by decide
theorem zubBin_ok_45_28 : checkZubBinI zubCert_45 zubP_45 28 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData45High
