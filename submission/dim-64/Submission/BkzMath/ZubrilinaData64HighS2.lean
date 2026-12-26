import Submission.BkzMath.ZubrilinaData64HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData64High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_64_4 : checkZubBinI zubCert_64 zubP_64 4 = true := by decide
theorem zubBin_ok_64_9 : checkZubBinI zubCert_64 zubP_64 9 = true := by decide
theorem zubBin_ok_64_14 : checkZubBinI zubCert_64 zubP_64 14 = true := by decide
theorem zubBin_ok_64_19 : checkZubBinI zubCert_64 zubP_64 19 = true := by decide
theorem zubBin_ok_64_24 : checkZubBinI zubCert_64 zubP_64 24 = true := by decide
theorem zubBin_ok_64_29 : checkZubBinI zubCert_64 zubP_64 29 = true := by decide
theorem zubBin_ok_64_34 : checkZubBinI zubCert_64 zubP_64 34 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData64High
