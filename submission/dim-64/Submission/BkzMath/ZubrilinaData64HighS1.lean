import Submission.BkzMath.ZubrilinaData64HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData64High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_64_3 : checkZubBinI zubCert_64 zubP_64 3 = true := by decide
theorem zubBin_ok_64_8 : checkZubBinI zubCert_64 zubP_64 8 = true := by decide
theorem zubBin_ok_64_13 : checkZubBinI zubCert_64 zubP_64 13 = true := by decide
theorem zubBin_ok_64_18 : checkZubBinI zubCert_64 zubP_64 18 = true := by decide
theorem zubBin_ok_64_23 : checkZubBinI zubCert_64 zubP_64 23 = true := by decide
theorem zubBin_ok_64_28 : checkZubBinI zubCert_64 zubP_64 28 = true := by decide
theorem zubBin_ok_64_33 : checkZubBinI zubCert_64 zubP_64 33 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData64High
