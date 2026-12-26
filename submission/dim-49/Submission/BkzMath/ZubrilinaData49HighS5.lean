import Submission.BkzMath.ZubrilinaData49HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData49High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_49_7 : checkZubBinI zubCert_49 zubP_49 7 = true := by decide
theorem zubBin_ok_49_12 : checkZubBinI zubCert_49 zubP_49 12 = true := by decide
theorem zubBin_ok_49_17 : checkZubBinI zubCert_49 zubP_49 17 = true := by decide
theorem zubBin_ok_49_22 : checkZubBinI zubCert_49 zubP_49 22 = true := by decide
theorem zubBin_ok_49_27 : checkZubBinI zubCert_49 zubP_49 27 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData49High
