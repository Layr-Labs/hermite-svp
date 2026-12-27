import Submission.BkzMath.ZubrilinaData61HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData61High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_61_4 : checkZubBinI zubCert_61 zubP_61 4 = true := by decide
theorem zubBin_ok_61_9 : checkZubBinI zubCert_61 zubP_61 9 = true := by decide
theorem zubBin_ok_61_14 : checkZubBinI zubCert_61 zubP_61 14 = true := by decide
theorem zubBin_ok_61_19 : checkZubBinI zubCert_61 zubP_61 19 = true := by decide
theorem zubBin_ok_61_24 : checkZubBinI zubCert_61 zubP_61 24 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData61High
