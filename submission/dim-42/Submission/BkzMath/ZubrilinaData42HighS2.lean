import Submission.BkzMath.ZubrilinaData42HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData42High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_42_4 : checkZubBinI zubCert_42 zubP_42 4 = true := by decide
theorem zubBin_ok_42_9 : checkZubBinI zubCert_42 zubP_42 9 = true := by decide
theorem zubBin_ok_42_14 : checkZubBinI zubCert_42 zubP_42 14 = true := by decide
theorem zubBin_ok_42_19 : checkZubBinI zubCert_42 zubP_42 19 = true := by decide
theorem zubBin_ok_42_24 : checkZubBinI zubCert_42 zubP_42 24 = true := by decide
theorem zubBin_ok_42_29 : checkZubBinI zubCert_42 zubP_42 29 = true := by decide
theorem zubBin_ok_42_34 : checkZubBinI zubCert_42 zubP_42 34 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData42High
