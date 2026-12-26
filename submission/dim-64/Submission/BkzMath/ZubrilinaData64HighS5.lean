import Submission.BkzMath.ZubrilinaData64HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData64High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_64_7 : checkZubBinI zubCert_64 zubP_64 7 = true := by decide
theorem zubBin_ok_64_12 : checkZubBinI zubCert_64 zubP_64 12 = true := by decide
theorem zubBin_ok_64_17 : checkZubBinI zubCert_64 zubP_64 17 = true := by decide
theorem zubBin_ok_64_22 : checkZubBinI zubCert_64 zubP_64 22 = true := by decide
theorem zubBin_ok_64_27 : checkZubBinI zubCert_64 zubP_64 27 = true := by decide
theorem zubBin_ok_64_32 : checkZubBinI zubCert_64 zubP_64 32 = true := by decide
theorem zubBin_ok_64_37 : checkZubBinI zubCert_64 zubP_64 37 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData64High
