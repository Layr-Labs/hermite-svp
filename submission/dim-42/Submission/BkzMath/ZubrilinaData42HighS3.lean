import Submission.BkzMath.ZubrilinaData42HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData42High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_42_5 : checkZubBinI zubCert_42 zubP_42 5 = true := by decide
theorem zubBin_ok_42_10 : checkZubBinI zubCert_42 zubP_42 10 = true := by decide
theorem zubBin_ok_42_15 : checkZubBinI zubCert_42 zubP_42 15 = true := by decide
theorem zubBin_ok_42_20 : checkZubBinI zubCert_42 zubP_42 20 = true := by decide
theorem zubBin_ok_42_25 : checkZubBinI zubCert_42 zubP_42 25 = true := by decide
theorem zubBin_ok_42_30 : checkZubBinI zubCert_42 zubP_42 30 = true := by decide
theorem zubBin_ok_42_35 : checkZubBinI zubCert_42 zubP_42 35 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData42High
