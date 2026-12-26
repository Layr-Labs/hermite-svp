import Submission.BkzMath.ZubrilinaData55HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData55High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_55_5 : checkZubBinI zubCert_55 zubP_55 5 = true := by decide
theorem zubBin_ok_55_10 : checkZubBinI zubCert_55 zubP_55 10 = true := by decide
theorem zubBin_ok_55_15 : checkZubBinI zubCert_55 zubP_55 15 = true := by decide
theorem zubBin_ok_55_20 : checkZubBinI zubCert_55 zubP_55 20 = true := by decide
theorem zubBin_ok_55_25 : checkZubBinI zubCert_55 zubP_55 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData55High
