import Submission.BkzMath.ZubrilinaData55HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData55High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_55_3 : checkZubBinI zubCert_55 zubP_55 3 = true := by decide
theorem zubBin_ok_55_8 : checkZubBinI zubCert_55 zubP_55 8 = true := by decide
theorem zubBin_ok_55_13 : checkZubBinI zubCert_55 zubP_55 13 = true := by decide
theorem zubBin_ok_55_18 : checkZubBinI zubCert_55 zubP_55 18 = true := by decide
theorem zubBin_ok_55_23 : checkZubBinI zubCert_55 zubP_55 23 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData55High
