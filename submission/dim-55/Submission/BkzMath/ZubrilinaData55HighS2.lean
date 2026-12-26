import Submission.BkzMath.ZubrilinaData55HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData55High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_55_4 : checkZubBinI zubCert_55 zubP_55 4 = true := by decide
theorem zubBin_ok_55_9 : checkZubBinI zubCert_55 zubP_55 9 = true := by decide
theorem zubBin_ok_55_14 : checkZubBinI zubCert_55 zubP_55 14 = true := by decide
theorem zubBin_ok_55_19 : checkZubBinI zubCert_55 zubP_55 19 = true := by decide
theorem zubBin_ok_55_24 : checkZubBinI zubCert_55 zubP_55 24 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData55High
