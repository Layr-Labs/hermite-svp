import Submission.BkzMath.ZubrilinaData61HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData61High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_61_5 : checkZubBinI zubCert_61 zubP_61 5 = true := by decide
theorem zubBin_ok_61_10 : checkZubBinI zubCert_61 zubP_61 10 = true := by decide
theorem zubBin_ok_61_15 : checkZubBinI zubCert_61 zubP_61 15 = true := by decide
theorem zubBin_ok_61_20 : checkZubBinI zubCert_61 zubP_61 20 = true := by decide
theorem zubBin_ok_61_25 : checkZubBinI zubCert_61 zubP_61 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData61High
