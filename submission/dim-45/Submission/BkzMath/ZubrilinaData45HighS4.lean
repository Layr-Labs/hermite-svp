import Submission.BkzMath.ZubrilinaData45HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData45High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_45_6 : checkZubBinI zubCert_45 zubP_45 6 = true := by decide
theorem zubBin_ok_45_11 : checkZubBinI zubCert_45 zubP_45 11 = true := by decide
theorem zubBin_ok_45_16 : checkZubBinI zubCert_45 zubP_45 16 = true := by decide
theorem zubBin_ok_45_21 : checkZubBinI zubCert_45 zubP_45 21 = true := by decide
theorem zubBin_ok_45_26 : checkZubBinI zubCert_45 zubP_45 26 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData45High
