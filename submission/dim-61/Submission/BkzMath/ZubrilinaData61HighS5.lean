import Submission.BkzMath.ZubrilinaData61HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData61High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_61_7 : checkZubBinI zubCert_61 zubP_61 7 = true := by decide
theorem zubBin_ok_61_12 : checkZubBinI zubCert_61 zubP_61 12 = true := by decide
theorem zubBin_ok_61_17 : checkZubBinI zubCert_61 zubP_61 17 = true := by decide
theorem zubBin_ok_61_22 : checkZubBinI zubCert_61 zubP_61 22 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData61High
