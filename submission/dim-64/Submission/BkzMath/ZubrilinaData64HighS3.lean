import Submission.BkzMath.ZubrilinaData64HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData64High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_64_5 : checkZubBinI zubCert_64 zubP_64 5 = true := by decide
theorem zubBin_ok_64_10 : checkZubBinI zubCert_64 zubP_64 10 = true := by decide
theorem zubBin_ok_64_15 : checkZubBinI zubCert_64 zubP_64 15 = true := by decide
theorem zubBin_ok_64_20 : checkZubBinI zubCert_64 zubP_64 20 = true := by decide
theorem zubBin_ok_64_25 : checkZubBinI zubCert_64 zubP_64 25 = true := by decide
theorem zubBin_ok_64_30 : checkZubBinI zubCert_64 zubP_64 30 = true := by decide
theorem zubBin_ok_64_35 : checkZubBinI zubCert_64 zubP_64 35 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData64High
