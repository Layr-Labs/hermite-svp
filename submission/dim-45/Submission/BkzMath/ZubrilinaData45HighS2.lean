import Submission.BkzMath.ZubrilinaData45HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData45High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_45_4 : checkZubBinI zubCert_45 zubP_45 4 = true := by decide
theorem zubBin_ok_45_9 : checkZubBinI zubCert_45 zubP_45 9 = true := by decide
theorem zubBin_ok_45_14 : checkZubBinI zubCert_45 zubP_45 14 = true := by decide
theorem zubBin_ok_45_19 : checkZubBinI zubCert_45 zubP_45 19 = true := by decide
theorem zubBin_ok_45_24 : checkZubBinI zubCert_45 zubP_45 24 = true := by decide
theorem zubBin_ok_45_29 : checkZubBinI zubCert_45 zubP_45 29 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData45High
