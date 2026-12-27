import Submission.BkzMath.ZubrilinaData61HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData61High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_61_6 : checkZubBinI zubCert_61 zubP_61 6 = true := by decide
theorem zubBin_ok_61_11 : checkZubBinI zubCert_61 zubP_61 11 = true := by decide
theorem zubBin_ok_61_16 : checkZubBinI zubCert_61 zubP_61 16 = true := by decide
theorem zubBin_ok_61_21 : checkZubBinI zubCert_61 zubP_61 21 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData61High
