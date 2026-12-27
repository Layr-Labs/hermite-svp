import Submission.BkzMath.ZubrilinaData61HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData61High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_61_3 : checkZubBinI zubCert_61 zubP_61 3 = true := by decide
theorem zubBin_ok_61_8 : checkZubBinI zubCert_61 zubP_61 8 = true := by decide
theorem zubBin_ok_61_13 : checkZubBinI zubCert_61 zubP_61 13 = true := by decide
theorem zubBin_ok_61_18 : checkZubBinI zubCert_61 zubP_61 18 = true := by decide
theorem zubBin_ok_61_23 : checkZubBinI zubCert_61 zubP_61 23 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData61High
