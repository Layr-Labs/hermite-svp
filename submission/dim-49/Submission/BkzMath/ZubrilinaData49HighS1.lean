import Submission.BkzMath.ZubrilinaData49HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData49High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_49_3 : checkZubBinI zubCert_49 zubP_49 3 = true := by decide
theorem zubBin_ok_49_8 : checkZubBinI zubCert_49 zubP_49 8 = true := by decide
theorem zubBin_ok_49_13 : checkZubBinI zubCert_49 zubP_49 13 = true := by decide
theorem zubBin_ok_49_18 : checkZubBinI zubCert_49 zubP_49 18 = true := by decide
theorem zubBin_ok_49_23 : checkZubBinI zubCert_49 zubP_49 23 = true := by decide
theorem zubBin_ok_49_28 : checkZubBinI zubCert_49 zubP_49 28 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData49High
