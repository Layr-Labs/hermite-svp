import Submission.BkzMath.ZubrilinaData64HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData64High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_64_6 : checkZubBinI zubCert_64 zubP_64 6 = true := by decide
theorem zubBin_ok_64_11 : checkZubBinI zubCert_64 zubP_64 11 = true := by decide
theorem zubBin_ok_64_16 : checkZubBinI zubCert_64 zubP_64 16 = true := by decide
theorem zubBin_ok_64_21 : checkZubBinI zubCert_64 zubP_64 21 = true := by decide
theorem zubBin_ok_64_26 : checkZubBinI zubCert_64 zubP_64 26 = true := by decide
theorem zubBin_ok_64_31 : checkZubBinI zubCert_64 zubP_64 31 = true := by decide
theorem zubBin_ok_64_36 : checkZubBinI zubCert_64 zubP_64 36 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData64High
