import Submission.BkzMath.ZubrilinaData49HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData49High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_49_6 : checkZubBinI zubCert_49 zubP_49 6 = true := by decide
theorem zubBin_ok_49_11 : checkZubBinI zubCert_49 zubP_49 11 = true := by decide
theorem zubBin_ok_49_16 : checkZubBinI zubCert_49 zubP_49 16 = true := by decide
theorem zubBin_ok_49_21 : checkZubBinI zubCert_49 zubP_49 21 = true := by decide
theorem zubBin_ok_49_26 : checkZubBinI zubCert_49 zubP_49 26 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData49High
