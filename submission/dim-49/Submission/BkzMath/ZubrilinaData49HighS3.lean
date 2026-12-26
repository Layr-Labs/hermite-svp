import Submission.BkzMath.ZubrilinaData49HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData49High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_49_5 : checkZubBinI zubCert_49 zubP_49 5 = true := by decide
theorem zubBin_ok_49_10 : checkZubBinI zubCert_49 zubP_49 10 = true := by decide
theorem zubBin_ok_49_15 : checkZubBinI zubCert_49 zubP_49 15 = true := by decide
theorem zubBin_ok_49_20 : checkZubBinI zubCert_49 zubP_49 20 = true := by decide
theorem zubBin_ok_49_25 : checkZubBinI zubCert_49 zubP_49 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData49High
