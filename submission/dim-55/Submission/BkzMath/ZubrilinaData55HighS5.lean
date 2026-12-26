import Submission.BkzMath.ZubrilinaData55HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData55High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_55_7 : checkZubBinI zubCert_55 zubP_55 7 = true := by decide
theorem zubBin_ok_55_12 : checkZubBinI zubCert_55 zubP_55 12 = true := by decide
theorem zubBin_ok_55_17 : checkZubBinI zubCert_55 zubP_55 17 = true := by decide
theorem zubBin_ok_55_22 : checkZubBinI zubCert_55 zubP_55 22 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData55High
