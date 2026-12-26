import Submission.BkzMath.ZubrilinaData55HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData55High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_55_6 : checkZubBinI zubCert_55 zubP_55 6 = true := by decide
theorem zubBin_ok_55_11 : checkZubBinI zubCert_55 zubP_55 11 = true := by decide
theorem zubBin_ok_55_16 : checkZubBinI zubCert_55 zubP_55 16 = true := by decide
theorem zubBin_ok_55_21 : checkZubBinI zubCert_55 zubP_55 21 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData55High
