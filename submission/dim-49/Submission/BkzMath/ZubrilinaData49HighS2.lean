import Submission.BkzMath.ZubrilinaData49HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData49High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_49_4 : checkZubBinI zubCert_49 zubP_49 4 = true := by decide
theorem zubBin_ok_49_9 : checkZubBinI zubCert_49 zubP_49 9 = true := by decide
theorem zubBin_ok_49_14 : checkZubBinI zubCert_49 zubP_49 14 = true := by decide
theorem zubBin_ok_49_19 : checkZubBinI zubCert_49 zubP_49 19 = true := by decide
theorem zubBin_ok_49_24 : checkZubBinI zubCert_49 zubP_49 24 = true := by decide
theorem zubBin_ok_49_29 : checkZubBinI zubCert_49 zubP_49 29 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData49High
